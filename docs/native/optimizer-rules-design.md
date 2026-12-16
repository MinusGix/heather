# Optimizer rules as theorems about words

A proposal for how the optimizer's rules and its `learn` search are written,
shared and read. It extends `optimizer-design.md` §4 ("an optimization is a
theorem"), which sketched a `rule` prefix before the rules existed, and
replaces that section's spelling with one that covers what the rules became.
See [what is built](#12-what-is-built) for registration, matching and
explanations, and [optimizer routes](optimizer-design.md#current-optimizer-routes)
for the two native drivers. The early sections preserve the proposal.
The design was agreed on 2026-11-16 (§11).
The work is tracked in `issues/optimizer-rules-as-theorems.md`.

## 1. What writing a rule costs today

A rule (`lib/native/function_ir/function_ir_rules.hthr`) is three pieces
written by hand, and the same rule is then spelled a fourth time in the
search:

```heather
// 1. The clause, over node constructors and ids.
fn within_add(o, l, r, a, b, c, d: Nat) → Clause {
    Clause([Is(Add(64, o, l, r)), Within(l, a, b), Within(r, c, d)], Within(o, a + c, b + d))
}
// 2. Its soundness, over a valuation and a tuple of premises (`held.right.left.right`).
theorem within_add_sound(o, l, r, a, b, c, d: Nat, fits: (b + d).leb(word_top()) = True): within_add(o, l, r, a, b, c, d).Sound() { … }
// 3. Its line of `rules()`, unpacking the numbers three times.
Rule::when(λ n => (num(n, 4) + num(n, 6)).leb(word_top()),
    λ n => within_add(num(n, 0), num(n, 1), num(n, 2), num(n, 3), num(n, 4), num(n, 5), num(n, 6)),
    λ n ok => within_add_sound(num(n, 0), num(n, 1), num(n, 2), num(n, 3), num(n, 4), num(n, 5), num(n, 6), ok)),
// 4. In function_ir_learn, the recogniser: by the rule's place in the table, numbers in the clause's order.
True => Passed([], seen.learn(o, Range(a.low + b.low, a.high + b.high), [l, r], Derive(4, [o, l, r, a.low, a.high, b.low, b.high]))),
```

What is wrong with that, in the order it hurts:

- **It does not read as what it says.** The rule is "a sum that cannot wrap
  lies within the sums of its parts' bounds". The clause says it in ids:
  `o`, `l`, `r` are numbers naming words, the reader has to hold which
  argument of `Add` is the output, and `Is`, `Within`, `AtMost` are the
  replayer's bookkeeping showing through.
- **The proof is mostly plumbing.** Each soundness proof introduces a
  valuation, walks a right-nested conjunction, rewrites by each node's
  equation, and only then proves something about words.
- **A side condition is a Boolean function of a list of numbers**, with the
  proposition it decides recovered by hand (`leb_below`).
- **A rule is named by its place in a list.** `Derive(44, …)` in a plan, in
  `learn` and in the probes. A user's module cannot add one.
- **`learn` restates every rule.** A mistake in the order of a `Derive`'s
  numbers is found as a replay refusal.

## 2. The proposal in one picture

**A rule is an ordinary theorem about words. The author never writes a
node, an id, a valuation, a clause or a guard.** The `rule` prefix reads the
theorem's statement and produces all four pieces of §1 from it.

The rules above and their neighbours, as they would be written (spelling of
the fact forms is §4's; operators are `u64`'s own):

```heather
rule theorem add_zero({w: Nat}, x: BitVec(w)): x + 0 = x

rule theorem within_add(l, r: u64, {a, b, c, d: Nat},
    left: l.within(a, b), right: r.within(c, d), fits: b + d ≤ u64::top()):
    (l + r).within(a + c, b + d)

rule theorem narrow_back(s: u64, {n, high: Nat}, small: s.within(0, high), fits: high < 2 ^ n):
    s.resize(n).resize(64) = s

rule theorem below_yes(l, r: u64, {a, b: Nat}, left: l.within(0, a), right: r.within(b, u64::top()), apart: a < b):
    l.below(r) = 1

rule theorem order_set(l, r: u64, below: l.below(r) = 1): l.nat() + 1 ≤ r.nat()

rule theorem join_shift(f: Buffer, i, a: u64, {n, sh, c: Nat}, joined: a = f.join(i, n) << sh):
    a << c = f.join(i, n) << (sh + c)

rule theorem join_word(f: Buffer, i: u64):
    f.join(i, 4) = f.word(i).swap_bytes().resize(64)
```

Each of these is a statement a reader of the library would write anyway, and
several already exist there. Rule 44 (two byte swaps cancel across a widen
and a narrow) stops being a rule of its own:

```heather
rule theorem BitVec::byte_swap_byte_swap(…): w.byte_swap(k).byte_swap(k) = w     // already in bitvec_bytes
rule theorem BitVec::resize_round_trip(…, fits: n ≤ m, …): a.resize(m).resize(n) = a   // already in bitvec_resize
```

The search applies the second, then the first. That is §4's "a library's
theorems are its clients' optimizations" from `optimizer-design.md`, and it
is why the statement form matters more than the sugar: the person who knows
a type's algebra tags its theorems in the type's own file.

## 3. How a statement is read

The prefix is a declaration-prefix generator written in Heather
(`docs/metaprogramming/value-definitions-design.md`), reading the theorem's
type as code (`fn-signature-reflection-design.md`). It classifies each
binder by its type and each hypothesis by what it mentions.

| In the statement | Becomes |
|---|---|
| A binder of a word type (`BitVec(w)`, `u64`, `u32`) | An id of the clause, at that width |
| A binder `f: Buffer` | A buffer's number |
| A binder of `Nat` | A literal: a number of the instance |
| A term built from the IR's operators over those (`l + r`, `x.resize(n)`, `f.word(i)`) | A node premise for each operator, with a fresh id for what it writes |
| A hypothesis that mentions only literals (`b + d ≤ u64::top()`) | A guard, decided by evaluation where the rule is applied |
| A hypothesis that mentions a word or a buffer | A fact premise: it has to be one of the fact forms of §4 |
| The conclusion `term = variable`, `= literal`, `= one operator` | `Move`, `Const`, or that node writing the left side's id |
| The conclusion `term = deeper term` | The inner operators are nodes the plan puts first (as the word load does), the outermost the conclusion |
| The conclusion a fact form of a term | That fact about the term's id |

The operators it knows are a table from a library function to a node
constructor (`BitVec::add` to `Add`, `BitVec::resize` to `Resize`, …), a
registered value like any other, so a target that adds a node adds a row.

A statement the generator cannot read is refused where it is declared, in
the statement's words: "the hypothesis `small` mentions the word `s` and is
not a fact the optimizer keeps (it keeps: a range, an order between two
words, …)", or "`x.popcount()` is not an operator of the IR". A theorem can
always be proved without being a rule, so nothing is lost by a refusal.

Some of today's rules have nothing left to say in this form, which is a
sign the form is right. `move_move` is `x = x`. `load_again` is "two reads
of `f.byte(i)` are one word", which is one term written twice. Both are
what the replayer's `Again` step (the same computation over the same
operands) is for, and the generator can say so.

## 4. Conditions, with no `when`

`optimizer-design.md` §4 named three kinds of condition by who answers
them. A separate `when` clause would cover only the first and would grow a
second language for conditions. Reading the hypotheses by what they mention
covers all of them with the one language there already is:

- **On the instance's literals.** A hypothesis over `Nat` binders alone.
  The generator asks for its `Decide` instance (`lib/std/core/bool.hthr`),
  uses the instance's bit as the guard and `decide_true` to hand the proof
  to the theorem. Anything decidable is a condition: a comparison, a
  conjunction, `n.divides(64)`, a membership in a table.
- **A certificate.** A literal that appears in no premise is supplied by
  the search. `order_join`'s `u` and `v` are that today. So "something more
  complex" than a comparison is a hypothesis `check(witness, …) = True`
  for any function, with the witness a literal the search finds and the
  kernel only checks. A linear-arithmetic step with its multipliers, or a
  path through a graph of orders, is one rule this way (§9.3).
- **On values.** A hypothesis about a word: a fact premise, found among the
  facts, and where it is not there, asked for (`optimizer-design.md` §5,
  facts on demand).
- **On the buffers.** A term `f.byte(i)`, `f.word(i)`, `f.join(i, n)`: a
  memory fact, which the replayer keeps until something may store.

**Fact forms.** The facts the replayer keeps (`Fact` in
`function_ir_replay.hthr`) get a spelling each, as a method on the word
they are about, so that a hypothesis is recognised by its head:

| Fact | Written | Meaning |
|---|---|---|
| `Within(x, a, b)` | `x.within(a, b)` | `a ≤ x.nat() ∧ x.nat() ≤ b` |
| `AtMost(x, m, y, n)` | `x.nat() + m ≤ y.nat() + n` | as written |
| `Low(x, y, sh)` | `x.low_byte() = (y >> sh).low_byte()` | as written |
| `Loaded(BufferLoad(x, f, i))` | `x = f.byte(i)` | the byte now at `i` |
| `Joined(x, f, i, n, sh)` | `x = f.join(i, n) << sh` | `n` bytes from `i`, joined |
| `Split(w, a, b, c, d)` | `w.bytes() = [a.low_byte(), …]` | a word's bytes are four low bytes |

`f: Buffer` stands for the bytes of buffer `f` as they are when the rule is
applied, which is what `Buffers()` at a number is in a clause's soundness.

## 5. Soundness is generated, and it is still required

A `Rule` carries its proof, so an unproved rule cannot enter a table. That
stays. What changes is who writes the part of the proof that is not about
words. From the theorem the generator writes the clause's `Sound` proof,
and it is the same three moves every time: read the words at the valuation,
rewrite the conclusion by each node premise's equation, hand the fact
premises (and the guard through `decide_true`) to the theorem.

`lib/_tests/native/function_ir/function_ir_rule_words_tests.hthr` checks
that this works for four of today's rules of different kinds (an equation,
a range with a guard, a chain of four nodes, a memory fact): each is stated
as a theorem about words with no node in it, and today's clause is proved
sound from it by exactly those moves, in two or three lines. The word
theorems came out shorter than the proofs they replace, because the
plumbing left.

For the author's own proof, the statement being about words means the
ordinary tactics apply: `simp` with `BitVec`'s default set, `omega` once
ranges are naturals. Most range and order rules should close by one call,
and the algebraic ones by naming a lemma.

One loosening worth having later: a **candidate** rule, stated and not
proved, which the search may use to report what it would gain and which no
certificate accepts. It tells you whether a rule is worth proving.

## 6. Tables: registered, named, in sets

- **`rule theorem` registers** the rule (`register def`, `registered(Rule)`,
  `docs/metaprogramming/registered-values-design.md`). The table a
  compilation uses is the registered rules of the program's import closure,
  so a user's module adds rules by declaring them.
- **A plan names a rule by its key** (`name_of(within_add)`), and the
  replayer looks it up in the table it is given. `replay_sound` already
  holds for any table of sound rules, so nothing proved changes. Whether
  the certificate carries keys or places in the closure's key order is a
  cost question for the build.
- **Sets**, as `simp` has (`SimpSet`): a target's set (what its
  instructions do cheaply), a default set, and a constant-time set that
  leaves out every rule whose result depends on data. A compilation names
  the sets it uses.
- **`rule_check`**, as `simp_check`: two rules that undo each other at
  equal cost, a rule no test function fires, a rule another subsumes.

## 7. Learn

`learn` is untrusted, so the question is only effort and reach. It is two
things today, and they want different treatment.

**Finding instances of rules.** Most of `Seen::pass` is: a node arrives,
look up what made its operands and what is known of them, check a guard,
propose `Derive(k, numbers)`. The generator has the premises as patterns,
so one matcher does this for every rule: it starts from the premise that
writes the id just passed, follows operand ids through `seen.made` (the
index it needs is already there), finds fact premises in the walk's
ranges, orders and loads, evaluates the guard, and proposes the instance
with its numbers in the clause's order by construction. A user's rule
fires without the user reading `learn`.

What the matcher needs beyond the statement is small and optional:

- **A direction.** An equation is applied left to right where the right
  side is cheaper by the cost the search already uses, so most rules need
  nothing. A rule can say `rule(always)` or `rule(never_alone)`.
- **A bound** for facts that chain (a range gives a range), which the walk
  has by being one pass.

**Strategies.** The word store (grouping four stores, `Paid`, `Four`), the
word load, guards from tests and `Again` are not one rule's instance. They
become registered **learners**: a record with a pass over the walk's state
and a node, run in a stated order, beside the matcher. A user can add one,
and it is outside what is trusted like the rest of the search.

### 7.1 What a learner can promise

A learner needs no proof to be safe: the replayer refuses a wrong plan. A
proof is still worth having where it says something a user would otherwise
find out by a refusal or a slow compile. None is required; a learner that
has one registers it beside itself, and the report (§8) and `rule_check`
show which it has.

| Property | Statement | What it buys |
|---|---|---|
| **Accepted** | Every plan it proposes replays: `replay(facts, learner(seen, node))` is never `None` | A refusal can no longer come from this learner. For the matcher this is one theorem for every rule: it proposes an instance only where the premises are among the facts and the guard is true. The first to prove |
| **No dearer** | The nodes out cost no more than the nodes in, by the search's cost | The optimizer never makes this function worse through this learner |
| **Bounded** | The plan is at most a stated multiple of the nodes it read | What the kernel pays to replay is linear in the function, whatever the function |
| **Settled** | Run on its own output it proposes nothing | No reason to run the pipeline twice. Checkable on the library's functions where a proof is awkward |
| **Finds it** | On a stated shape it fires: "four byte stores in a row into one buffer, of the four low bytes of one word's shifts, become a word store" | The optimization is part of the library's contract, and a change that loses it fails a theorem and not a benchmark |
| **Monotone** | With more facts it proposes no less | Adding a rule or a domain cannot lose an optimization |

"Accepted" and "Bounded" are about the learner and the replayer and are
provable now. "Finds it" is the one a reader cares about, and today it is
stated only at examples, as the probes that evaluate a search on one
function. The general statement needs the shape as a predicate on a list of
nodes, which the rule's own premises (§3) already are for a single rule.

## 8. Reading what the optimizer did

The same statements serve as the report. A plan step and a refusal print
in the rule's own words, with the instance's words named as the source
names them where there is a name:

```
i + 4 within 4 ..= 60          by within_add   (i within 0 ..= 56, 4 within 4 ..= 4)
(i + 4) below len = 1          by ordered_below (i + 4 + 1 ≤ len)
join(block, i, 4)              = word(block, i).swap_bytes().resize(64)   by join_word
not applied: narrow_back at t9: needs `s within 0 ..= 255`, known `s within 0 ..= 4095`
```

`compile-x86 --explain-optimizer` printing that per function is the
optimizer's `simp_show`. A page listing every registered rule with its
statement is generated from the same data.

## 9. Bolder options

These go further than the syntax. Each stands alone, and each is a choice.

### 9.1 Domains: an analysis is one registered thing

Rules 2 to 6, 16 to 18 and 39 are one abstract interpretation: a range for
each operator from its operands' ranges. As rules they have three limits
that no spelling removes:

- **A rule cannot say what holds where two paths meet.** After a
  conditional the range of a word is the hull of its range on each arm.
  That is a property of ranges, not of any node.
- **A rule cannot say what holds around a loop.** "The counter stays below
  the length" is a fact that holds at the head because it held on entry and
  the body keeps it. This is the loop law with the counter's range, which
  the word load and the word store both stop at today.
- **The search repeats the rules.** `learn` computes `a.low + b.low` to
  know what to propose, and the rule computes it again to be checked.

A **domain** is what is known of one word, with the operations those three
need, and one theorem for each:

```heather
record Domain<A> {
    Holds: A → u64 → Type,                    // what an element says of a word
    top: A,                                   // nothing known
    meet: A → A → A,                          // both of two things known
    join: A → A → A,                          // what holds on either of two paths
    below: A → A → Bool,                      // `a` says at least what `b` does
    of: Node → (Nat → A) → A,                 // of the word a node writes, from its operands'
    from_test: Node → Bool → (Nat → A) → List<Learned<A>>,   // of a test's operands, from its bit
}

class Domain::Sound<A>(d: Domain<A>) {
    top_holds: (x: u64) → d.Holds(d.top, x),
    meet_holds, join_holds, below_holds: …,
    of_holds: (node: Node, known: Nat → A, values: Valuation()) →
        NodeHolds(values, node) → ((id: Nat) → d.Holds(known(id), values(64, id))) →
        d.Holds(d.of(node, known), values(64, node.writes())),
    from_test_holds: …,
}

register def ranges: Domain<Range> = …;       // today's `Range`, `Range::meet`, and rules 2–18, 39 as `of`
```

The author does not write `of` by cases over node constructors. The cases
are the `rule theorem`s whose conclusion is the domain's fact and whose
conclusion's numbers are computed from the premises' (`within_add` is one:
`a + c` and `b + d` come from the premises). The generator groups those by
the operator they are about and writes `of`, with `of_holds` from their
proofs. So a domain is declared by naming its lattice, and filled by rules
written as in §2.

What the replayer does with a registered domain:

- **At a node**: one step, "know what the domains say", which evaluates
  `of` once and adds the fact. It replaces a `Derive` per node and the
  search's copy of the arithmetic.
- **After a conditional**: the facts are the `join` of the arms', where
  today they are forgotten.
- **At a loop**: the plan names an element for each word the loop writes
  (the search's guess). The replayer runs the body's nodes once from those
  elements and checks the result is `below` them. `join_holds` and
  `below_holds` make that an induction proved once, for every domain.
- **A request** (`optimizer-design.md` §5: "is this index below that
  length?") is answered by asking each domain.

Other domains of the same shape, each a page: **known bits** (a mask of
bits known zero and one known set, which decides `x & m = x` and alignment),
**nonzero**, **a multiple of** (strides), **the low byte of** (today's
`Low`). A DSL or a backend registers its own: "a valid index into this
table", "a normalised float". Two domains inform each other through rules
between their facts, which are ordinary `rule theorem`s (`sum_within_low`
is one from a range to an order).

What a domain of this shape cannot hold is a fact about two words (an
order, §9.3) or about two runs (that a value does not depend on a secret).
The first is a relational domain with the same operations over a different
carrier. The second is not a property of a valuation and is out of scope
here.

### 9.2 Open fact forms

`Fact` is a closed inductive with seven constructors and `Facts` a record
with a field for each. A user's domain cannot add a kind. Making a fact a
registered form (its meaning over a valuation and the buffers, its
equality, whether a store forgets it) with the facts keyed by form opens
that. It touches the replayer's proved core and what a lookup costs the
kernel, so it comes after the surface, and only if 9.1 shows the demand.

### 9.3 Orders are a graph, and one rule with a certificate

An order fact is `x + m ≤ y + n` with `x` and `y` words read as naturals
and `m`, `n` literals. Subtract and it says `x − y ≤ n − m`: one word is at
most another plus a constant. Draw each as an edge from `x` to `y` with
that constant as its weight. A range joins the same picture through one
extra vertex for zero: `x.within(a, b)` is an edge each way between `x` and
zero.

```
        ≤ −1            ≤ −4             ≤ 0
   i ─────────▶ end   i+4 ◀──────── i    end ─────────▶ len
   (i < end)          (i+4 is i plus 4,   (end ≤ len)
                       no wrap)
```

Then:

- **Two edges that meet compose**, weights added: `i − end ≤ −1` and
  `end − len ≤ 0` give `i − len ≤ −1`. That is `order_join` (rule 24).
- **"Is `i + 4 ≤ len` known?" is a shortest path**: is there a path from
  `i` to `len` whose weights sum to at most `−4`.
- **A cycle of negative weight is a contradiction**, so the code reached
  under those facts is dead. Nothing finds that today.

What `learn` does now is keep a list of orders and, when a new one
arrives, join it with every one it knows that it meets
(`Seen::knowing`, `known_joined`), each join a `Derive(24, …)` in the plan,
under a cap on how many it keeps. So it pays for every pair whether or not
anything asks, it loses chains past the cap, and the plan carries a step
for each pair.

As a graph: the walk records only the edges that are created (a test's
bit, a sum that cannot wrap, a range). When something asks (a comparison
to decide, a bound for a load), it finds a shortest path, and the plan
gets **one** step whose numbers are the path. The rule behind it is one
theorem, by induction on the path:

```heather
rule theorem order_path(path: Path, wanted: Order, enough: path.weight() ≤ wanted.weight()):
    path.Holds() → wanted.Holds()
```

Here the path is §4's certificate: literals the search supplies and the
kernel checks by adding weights. Of today's order rules, the ones that
create an edge stay as written (20, 21, 25 to 28), and the ones that
compose or convert (24, 34, 35 and the range-to-order pair) are this one.

Abstract interpretation calls this the zone domain. It is the relational
domain §9.1 points to, with `join` the edgewise maximum. The same shape
with a multiplier on each edge is linear arithmetic by a Farkas
certificate, for `2 * i + 1 ≤ n` (`cutsat`'s certificate is the precedent
in the library).

### 9.4 Saturation for the equations

With rules as equations and the matcher generic, the search for the
equational rules is equality saturation: put the function's terms in an
e-graph, apply every rule in both directions until nothing new appears or
a budget ends, extract the cheapest term for each word the function still
needs, and emit the rewrites that reach it as the plan. It removes the
phase-ordering problem (a rule that only pays after another fires) and
the per-rule direction of §7.

The library has the graph (`lib/std/data/egraph.hthr`, built for `grind`):
classes closed under congruence, `union` with a justification of any
type, `ematch` for a pattern's instances up to the classes, and `explain`,
which folds the one path between two members of a class through a
client's algebra. Here the operator is a node constructor at a width, the
justification is a rule's instance, and the algebra `explain` folds into is
plan steps: a given edge is a `Derive`, a congruence is `Again`. So the
plan comes out of the module as it stands. What is to write:

- **Extraction**: the cheapest member of each class by the search's cost,
  bottom up, with sharing counted once.
- **A schedule and a budget**: which rules to match each round, and when
  to stop, since some rules (commutativity, associativity) grow the graph
  without end.
- **Conditions**: a rule with a fact premise reads it from the class. A
  class carries what each domain knows of it (§9.1), joined when classes
  meet, which is the e-class analysis of the egg design.

The kernel replays only the chosen chain, so the graph is untrusted and
its own soundness theorems are not needed here.

### 9.5 Rules found by machine

`optimizer-design.md` §4 already leaves this door open. With statements as
theorems about words and a `bv`-style decision for small ones, a tool can
enumerate small terms, keep pairs that agree on test inputs as candidate
rules (§5), measure what each gains on the library's own functions, and
prove the ones that pay.

## 10. Build order

Each step lands alone and leaves the optimizer producing the same code.

1. **Fact forms and operator table** as library definitions (§3, §4), and
   the generated soundness as a tactic (`rule_sound`), used by hand on
   today's clauses. No language change.
2. **`rule theorem`**: the generator, registering by name; port rules 0 to
   44; plans name rules by key; `rules()` goes. `load_again` and
   `move_move` go to `Again`.
3. **The matcher** in `learn`, with "Accepted" (§7.1) proved for it, the
   single-rule recognisers ported onto it and the strategies as registered
   learners.
4. **The report** (§8) and `rule_check`.
5. **Saturation** (§9.4) for the equation rules, on the library's e-graph.
6. **Domains** (§9.1), ranges first, then facts where paths meet and the
   loop check.
7. **Open fact forms** (§9.2), then the order graph (§9.3) as the first
   relational one, tagged library theorems replacing composite rules, and
   rules found by machine (§9.5).

## 11. Decided

Minus, 2026-11-16:

- **The surface** of §2 to §4: a plain theorem about words under a `rule`
  prefix, hypotheses read by what they mention, no `when`. The fact
  spellings of §4 stand ("decent enough if a bit odd").
- **The report** of §8 is wanted.
- **Learners are encouraged to carry correctness properties**, none
  required (§7.1 is the list offered in answer).
- **Saturation: yes**, on the e-graph work the library has, since the
  rules will be many.
- **Open fact forms are valuable**, for stranger backends and properties.
- Domains and the order graph: sketched further at his request (§9.1,
  §9.3), not yet ruled on. Rules found by machine: liked, later.

## 12. What is built

The [rule table](../../lib/native/function_ir/function_ir_rules.hthr)
combines the library entries with registrations from the client.
`Tables::of` builds the search tables. `rules_with` supplies the ordered
rules for replay. Plans still refer to entries by position.

- **`rule_sound`** (`lib/native/function_ir/function_ir_rule_sound.hthr`):
  a clause's soundness from a theorem about words. It reads each premise
  at the valuation, rewrites the rest by the equation of each node premise
  and hands the fact premises to the theorem. `given` passes proofs of the
  theorem's guards.
- **`rule theorem`** (`function_ir_rule.hthr`): the theorem is published as
  written, and beside it `name_entry`, whose `rule` is the clause the
  statement stands for with its guard and its soundness.
- **The library rules** in `function_ir_rules.hthr` are `rule theorem`s, and
  `rules()` lists each `name_entry.rule` in its old place. No clause, no
  soundness proof over a valuation and no unpacking of numbers is written
  by hand there any more.
- **A rule's numbers** are its binders in the order written, then the word
  each operator writes, outermost first. A plan's `Derive` or `Know` gives
  them in that order.
- **A term written twice is one node**: the sum in a hypothesis and in
  the conclusion of `sum_tested_low` is one `Add`. Terms are compared as
  written, not by conversion.
- **A hypothesis about a word the theorem binds** (`a = 0` for a binder
  `a`) is a premise kept as a fact; one about a term (`l.below(r) = 1`) is
  the term's node and what it is. A move is an equation of two bound
  words: `o = s`.
- **Plans still name a rule by its place** and give its numbers in order.
  Porting a rule reordered its numbers, so every plan that names it
  changed with it. That is the cost step 3 removes: the matcher finds the
  numbers from the statement.

- **The matcher** (`function_ir_match.hthr`): a `rule theorem` also
  publishes the shape of its clause (`name_entry.pattern`): each
  premise's kind, and which of its numbers are the rule's own and which
  are computed (a literal, a sum). `Matchable::found_at` starts from the
  premise that writes what the conclusion writes, follows each operand to
  the node the walk passed for it, reads each range premise from the
  ranges known, makes the rule's clause at the numbers found (which runs
  the guard) and proposes the instance only where every premise is a node
  passed or a range known. `Seen::matched` in `learn` writes the plan:
  the node dropped, the ranges read derived, the rule, and the node the
  conclusion gives written in its place.
- **`matchable()`** in `function_ir_rules.hthr` lists the rules the search
  applies this way, including `add_zero`, `narrow_back` and `swap_twice`.
  The last two were recognisers written by hand in `Seen::replaced` and are gone;
  their plans are the same. `add_zero` had no recogniser: it fires now
  because it is stated and listed.

- **`ranging()`** lists the nine rules that give the range of the word a
  node writes (`within_const`, `_move`, `_add`, `_shift`, `_narrow`, `_or`,
  `_and`, `_and_right`, `_sub`). `Seen::bounding` tries them at each node
  passed and keeps the narrowest range found, the first of equals; the
  arms of `Seen::pass` that named those rules by place are gone. For that
  `within_narrow` states its bound (`Nat::pow(2, from) - 1`) and no longer
  takes it as a number with a guard: a number only a guard constrains is
  one the matcher cannot find.

- **A rule registers itself.** `rule theorem name` publishes one value,
  `name_entry: RuleEntry` (the rule, its clause's shape, its name, and
  whether it is one of the library's own), with the declaration form `AsRegistered`, so
  `registered(RuleEntry)` lists it wherever its module is imported.
- **A compilation's tables are the library's rules and the program's.**
  `Tables::of(entries)` (`function_ir_rules.hthr`) keeps the library's
  rules in their places in `library()` and adds every other registered rule
  after them: to the replayer's table, and to the search by its shape (a
  rule that concludes a node rewrites, one that concludes a range gives
  ranges). The stages and the searches take the entries as a parameter
  whose default is `registered(RuleEntry)`, which is read where the call
  is: `compile-x86`'s reads and its certificate are modules that import
  the program, so they get the program's rules with no text naming them.
- **`examples/x86-native/own_rule.hthr`** is a program that declares
  `sub_self` (first `or_zero`, which the standard set now has, then
  `add_sub_left`, which the search of §9.4 now finds from `add_sub`) and
  is compiled with it: the subtraction and the add are gone from its
  code, and stay without the rule (`crates/cli/tests/native_own_rule.rs`).

- **`compile-x86 --explain-optimizer`** prints, for each function, a line
  for each rule the replays it kept used (§8): the conclusion at the
  instance, the rule's name, and the premises it stood on.

  ```
  function 0: 7 rules used
    t5 = t4 < t1 = 1   by below_yes   (t4 within 0 ..= 0, t1 within 1 ..= u64::MAX)
    t8 = t6.resize(8).resize(64) = t6   by narrow_back   (t6 within 0 ..= 255)
    t9 = t1 - t1 = 0   by sub_self
    t10 = t8 + 0 = t8   by add_zero
  ```

  A line is read off the clause the rule makes at the plan's numbers, the
  one the replayer checked (`function_ir_explain.hthr`: `Clause::line`,
  `plan_explained`). A word is `t` and its id; a word a premise computes is
  said as that computation, so the line reads as the statement does, and
  only the premises the line's words do not already say are listed. The
  name is the theorem's, which a `RuleEntry` carries as character codes.
  Not built: a word by its source name, and the page of every registered
  rule.

- **`--explain-optimizer=all` also says where a rule was not applied.** A
  line names a node of the function kept, the rules whose nodes are the
  ones there and that made no instance, and what was known of the words
  whose ranges they read:

  ```
    not applied at t6 = t5.resize(64): narrow_back   (known: t4 within 0 ..= 4095)
    not applied at t24 = t23 < t8: below_yes, below_no   (known: t23 within 0 ..= 255)
  ```

  A rule's shape is its premises that are nodes (`Matchable::shaped`,
  `function_ir_match.hthr`): where those fit and the rule gives nothing, a
  range or its condition kept it. The report walks the function as the
  search does (`StructuredRegion::missing` beside `StructuredRegion::learn`,
  in `function_ir_explain.hthr`, so a plan's proof pays nothing for it) and
  asks at each node kept (`node_missed`). A rule that reads ranges is
  listed only where something is known of a word it reads, and one that
  gives a range only where every word it reads is known, so a sum of a
  word nothing is known of has no line. It differs from §8's sketch in one
  thing: it says what was known and not what was needed, since a rule's
  condition is a function and has no statement to print. The lines are
  under `=all` because every test a program really makes has one.

- **A rule that decides a bit is found the same way.** A rule whose
  conclusion is that a bit is a constant (`l.below(r) = 1`, `a | b = 0`)
  is no rewrite: the node stays and the walk keeps the bit
  (`decided_among`, `Seen::settled_bit`). `below_yes`, `below_no` and the
  three `or_of_…` rules are in `matchable()`, and the arms of the search
  that named them by place are gone. A premise `a = 1` about a bit is read
  in the bits the walk decided (`Walked::of_kind`), since no node made the
  bit a constant. A program's own rule of this shape is used with nothing
  more written.

- **A rule is tried only where it can fit.** A `Matchable` keeps the kind
  of the node that writes the word its conclusion is about
  (`RulePattern::head`), and a node of another kind is not read against
  it. The search is evaluated by the kernel wherever a test states a plan
  by `refl`, so what a table costs is steps of every such proof: without
  this each node paid for every rule of the table.

- **What a branch's test says in its arm is found the same way.**
  `below_left`, `below_right`, `above_left` and `above_right` conclude a
  range of an operand, a word no premise writes, so they are read at the
  node whose bit their premises test (`RulePattern::tested`,
  `RuleEntry::at_test`, the table `testing()`), where the walk has taken
  the arm and knows the bit. `Seen::narrowed` narrows a word's range where
  a rule says more than is known (`narrowed_among`); the arithmetic that
  named rules 9 to 12 is gone. A program's own rule with a premise
  `l.below(r) = 1` and a range for its conclusion joins that table.
- **A branch can also imply facts about its input bits.** In the
  [runtime search](../../lib/native/function_ir/function_ir_learn.hthr),
  `Seen::taking_in` descends through a false OR. It proposes `Derive`
  steps for `or_clear_left` and `or_clear_right` using library positions
  13 and 14. The [replayer](../../lib/native/function_ir/function_ir_replay.hthr)
  checks the actual entries. This direction of reasoning differs from
  `decided_among`, which uses operand facts to determine the result bit.

  A possible extension is to index implications by the tested operator
  and the taken bit. Reuse the tested-premise matching in `testing()`
  for range conclusions.
  Resolve rule positions from the table when constructing the search
  index. Keep numeric arguments in the checked plan. This would let a
  true AND imply both operands without putting another pair of positional
  constants in the walker. An unknown input to a true OR must remain
  unknown unless another premise decides it. See the [scanner example](optimizer-design.md#worked-example-for-the-scanner-guard).
- **A pattern keeps literals, and `Succ` of a rule's number.** A slot is
  `Exactly(n)` for a literal, so a node of another width or a bit of the
  other value fails as it is read and the rule is not made; in a range it
  is an end the known range need only be inside. `After(k)` is `Succ` of
  the rule's number `k`: `r.within(0, Succ(b))` gives `b` from the range
  read, which a computed slot could not.
- **Premises are read until every number is found**, which is one round
  for most rules.

- **A program registers a learner.** `Learner` (`function_ir_match.hthr`)
  is a function from what the walk has (`Walked`) and a node to a proposal,
  `Proposed(rule, numbers)`: a rule's entry and its numbers there.
  `register def name: Learner = …` enters one, and the searches take the
  learners as a parameter whose default is `registered(Learner)`, read
  where the call is as the rules are, so `compile-x86` asks a program's
  learners with nothing naming them. The walk asks them at a node no
  rule's statement rewrote (`Seen::instance`, `proposed_among`). A
  proposal is made an instance exactly as the matcher's are: the rule's
  place is found by its name in the table, the rule's clause at the
  numbers must write another node for the one read, and its premises must
  be what the walk has (`Proposed::instance`); the walk then derives the
  ranges it needs and the replayer checks the step. So a learner says only
  where to look, and one that proposes too much is not believed.
  `examples/x86-native/own_learner.hthr` is a program whose rule `mask_low`
  has a number (`k`, of the mask `2^k - 1`) no node gives, with the learner
  that finds it (`crates/cli/tests/native_own_rule.rs`). This is the
  learner for a rule's instance; a learner of §7's other kind, a strategy
  over a whole function (the word load, the word store, the guard), is
  not registered yet: those are searches `compile-x86` names in its own
  order (`verified.rs`, `optimize`).

- **"Accepted" is proved for a step** (§7.1,
  `function_ir_accepted.hthr`). `Among(had, at, facts)` says the
  replayer's facts have what the walk has where a rule is read: the node
  that made each word, each bit decided, and a range at least as narrow of
  each word. Under it an instance found is a step the replayer takes:
  `Matchable::found_accepted` (a rewrite or a bit), `ranged_accepted`,
  `told_accepted`, and `Proposed::accepted` for what a learner proposes.
  Each is one theorem for every rule, a program's own included, because
  an instance is the rule's own clause with each premise checked against
  the walk (`Among::knows_all`, `Among::derives`). So a rule or a learner
  a program adds cannot be why a plan is refused at its step. What is
  not proved is that the walk keeps `Among` from node to node (that it
  derives each range before a step reads it, `explain` and `pending`),
  which is the statement about a whole plan.

- **A set of rules is a module, and the standard set is on** (§6; Minus,
  2026-11-16: on by default, "we'll want a big standard list").
  `function_ir_identities.hthr` has the plain identities of words as
  `rule theorem`s (`or_zero`, `zero_or`, `zero_add`, `sub_zero`,
  `xor_self`, `and_zero`, `add_sub`, `sub_add`, the shifts by no places).
  They are not among the library's placed rules: `compile-x86` imports the
  module into every compilation's reads and certificate
  (`OPTIMIZE_IMPORTS`, `verified.rs`), so they are registered there as a
  program's own rules are (`examples/x86-native/rule_set.hthr`). A rule
  added to the module is in every compilation with nothing else written.
  The library's own tests do not import it, so their plans and what their
  proofs cost do not move with the list.
- **A rewrite gives way to a decision, and never writes a bit's move.**
  With the set on, `x | 0 = x` fitted an or of two clear bits before the
  rule that decides it (`or_of_clear`) was asked, and left a move of a bit:
  the walk knew nothing of that bit, the tests that read it stayed
  undecided, and the lowering has no code for a bit's move, so it refused
  the function and the compile kept the one before the walk (the linked
  SHA-256 grew). `Seen::matched` now asks first whether a rule decides the
  node's bit (`Seen::settles`) and does not apply a rule whose node is a
  bit's move (`Node::moves_bit`); `bits_kept` in
  `function_ir_identities_tests.hthr` holds both. A copy of a bit in the
  lowering would retire the second. `HEATHER_OPTIMIZE_TRACE=1` makes
  `compile-x86` say what each search found and each test of a function
  made answered, and prints a function the lowering refused, which is how
  a stage the compile declined is seen.
- **Saturation, the first version: a search through a word's other
  spellings** (§9.4; Minus, 2026-11-16: "Let's start on saturation").
  A rule's node is over words the function already has, so a word is a
  class and the nodes the rules give for it are the class's members, with
  no graph beside the walk. At a node the walk closes the node under every
  rewriting rule that reads no range (`spellings_closed`), then does the
  same with each word the node reads spelled each other way the rules give
  (`Seen::spellings_reading`), and writes the lightest spelling
  (`Node::weight`: a move, then a constant, then the rest) with the steps
  that derive it: `Drop`, a `Derive` for each rule on the way, `Emit`
  (`Seen::searched`). The replayer and the report are as they were; the
  report says each step, `t9 = t1 + t8 = t8 + t1   by add_comm` and then
  `t10 = (t8 + t1) - t1 = t8   by add_sub`.
  - The standard set has `add_comm`, `and_comm`, `or_comm`, `xor_comm`. A
    node with its operands turned gains nothing, so no walk writes one
    (`Node::turned`, `matched_among`); the search follows them. A rule is
    then stated one way round: `zero_or` and the example's first
    `add_sub_left` are found from `or_zero` and `add_sub`.
  - It is asked for: `learn_plan(spellings := n)`, `find_learned(spellings
    := n)`, with `n` the spellings followed from one node (`Tables.spellings`,
    zero by default). `compile-x86` asks with eight; the library's plan
    tests do not, so what their proofs cost has not moved
    (`turned_left`, `turned_searched` in `function_ir_identities_tests.hthr`).
  - What it is not yet, against §9.4. Two words that are equal are
    one class only after a copy walk has read through the move between
    them, not during a search; the library's e-graph and its congruence
    are for that, and are not used here. Rules that read a range are taken
    as the plain walk takes them, first fit. The cost is a weight of three
    classes and a depth, and not what the lowering emits.
- **New words: a rule whose other side reads a node the code does not
  have** (Minus, 2026-11-17: "Continue onto the next piece").
  `(x + a) + b = x + (a + b)` was already read by the generator as §3's
  table says: `a + b` is a premise of the clause with a word of its own,
  which nothing leads to from the node the rule is read at. Three pieces
  make it apply.
  - **The matcher** (`Matchable::helped`, `found_helped` in
    `function_ir_match.hthr`): where the premises leave exactly one number,
    the clause is made with that word unput, which gives the node, and the
    instance is found where a word a rule wrote another node for was
    computed by a node alike it. Such a word keeps its earlier node
    (`Seen::respelled`) under a key made of what the node computes and
    from which words (`Node::alike_key`, `Walked::earlier`): the sum of
    two constants is still that sum for `add_assoc` once `add_consts` has
    written it as a constant, and the replayer's facts have both. The key
    is one read. Looking through every node of the function for one alike,
    at each sum of a sum and each spelling of it, was more than SHA-256's
    compile had memory for; a sum the code already has that no rule
    rewrote is so not found, which a table of every node by its key (what
    congruence needs too) would give. Only a rule whose conclusion reads a
    word a premise writes and no premise reads is tried this way
    (`RulePattern::lends`).
  - **The ask** (`Seen::helping`): where no word is, and the rules give
    the node a cheaper spelling (`Seen::folds`), the walk asks for it,
    with the words the fitted node reads as what to wait for
    (`Wants.nodes`). Associativity alone asks for nothing; with
    `add_consts`, a sum of two constants is asked for.
  - **The stage** (`Function::find_helped`, `StructuredRegion::helped` in
    `function_ir_optimize.hthr`): an inlining stage puts each node asked
    for after the leaf that writes the last word it waits on, with an id
    from the bound up, as the word loads are put. Nothing new is proved:
    it is `Sites::Put`. `compile-x86` then walks, copies and sweeps, and
    keeps the result where the lowering takes it.
  - **The cost** has a second part for this: between two spellings of a
    weight, the one whose operands are computed from less far back
    (`Seen::cost`), and only where it frees what the node read
    (`Seen::frees`): each word the node read and the spelling does not is
    a constant or is read once in the function (`Tables.reads`, counted by
    `StructuredRegion::reads` when the walk searches). `x + c` reads `x`
    where `(x + a) + b` read `x + a`, which the sweep then takes; where
    something else reads `x + a` the code would keep both sums, so the
    spelling is not taken and the node is not asked for (`sums_shared`,
    `shared_not_asked`).

  ```
  t15 = 3 + 4 = 7   by add_consts
  t12 = (t6 + t9) + t11 = t6 + (t9 + t11)   by add_assoc
  ```

  (`stepped` in `examples/x86-native/rule_set.hthr`, 53 bytes to 43;
  `sums_asked`, `sums_found`, `open_not_asked` in
  `function_ir_identities_tests.hthr`.) One node is put per instance and
  one round is run, so a chain of three constants folds two of them; a
  node that itself needs a node put waits for a schedule that repeats the
  stage.
  - **Only the walk after a node was put pays for this.** Reading the
    nodes rules wrote others for, the read counts and the weighing by what
    a spelling frees are on where the walk is given `asking`
    (`Seen::lends`): `find_learned(spellings := 8, asking := 8)`, which
    `compile-x86` runs after `find_helped` found something. The walk that
    asks is a plain walk with `asking` alone, tried against the rules that
    could want a node (`Tables.lending`). On in every searching walk, the
    piece cost SHA-256's compile a quarter more search; so confined, the
    one asking walk per function, about a twelfth. The linked gate was at
    its CPU rail before and is past it with that, so it has the long rail
    (`issues/optimizer-search-compile-cost.md`, which is also where the
    search's own cost is taken up: half of a warm SHA-256 compile).
  - **A sum that indexes stays a sum** (`Seen::settles`). The hand-written
    recognisers know an index as a base and a constant (`Ordered.sums`):
    the joins of byte loads into one load, and the comparison of a wide
    access's last byte, which the lowering reads. With `add_consts` on,
    `60 + 1` became `61` and `60 + 3` became `63`, the four loads stayed
    four or the joined load was refused, and SHA-256 grew by a tenth. A
    sum of two constants a load or a store indexes by, or that is past
    such an index, is so not rewritten (`consts_folded`, `index_kept`).
    This is a recogniser's reading leaking into the rules: it goes when
    the joins and bounds read a constant index, or are rules themselves
    (`issues/optimizer-constant-index-recognisers.md`).

  ```
  optimize: function 15 lowering `taken_worded_15`: refused
  ```

  is how `HEATHER_OPTIMIZE_TRACE=1` showed it. The linked SHA-256 is
  unchanged by this piece: its sums are of words, not constants.
- **The walk keeps every node that computes a word** as what made it
  (`Seen::computing`), and the node a rule wrote for another. Before, it
  kept the kinds the hand-written recognisers read, so a rule whose
  statement has two nodes fired only where the inner one was of such a
  kind, and a rule did not read what an earlier rule had made
  (`tangled_untangled` in `function_ir_identities_tests.hthr`: `add_sub`,
  then `xor_self`, then `or_zero` of that zero). A node that reads or
  writes a span is not kept: the replayer's facts have it only where it
  stands.

What is left of step 3: the rules that decide a bit from an order or give
an order are still proposed by hand, and go with the order graph of §9.3;
the library's strategies are not registered learners yet, a learner
proposes rewrites only (no bit, no range), and "Accepted" is a step's, not
yet a whole plan's.
The library's own rules keep their hand-written places (`library()`,
`matchable()`, `ranging()`) while recognisers in `learn` still name rules
by place; a user's rule needs no list.

What a statement can say, as built:

| In the statement | Read as |
|---|---|
| A binder `n: Nat` | A literal |
| A binder `x: BitVec(w)` | A word, by its id |
| A binder `f: BufferNow` | A buffer, by its number, with the bytes it has where the rule is used |
| `+`, `-`, `&`, `\|`, `⊕`, `<<`, `>>` or the methods, the shifts by a literal, `rotr`, `swap_bytes`, `resize`, a literal, `l.below(r)` (and `BitVec::ofBool` of a comparison's bit) | The node of that operator, its output the next number |
| `x = y` for two bound words | `Is(Move(w, x, y))` |
| `x.within(a, b)` | `Within(x, a, b)` |
| `x.toNat() + m <= y.toNat() + n` | `AtMost(x, m, y, n)` |
| `x = f.byte(i)` | `Loaded(BufferLoad(x, f, i))` |
| `x = f.word(i)` | `Loaded(WideLoad(4, x, f, i))` |
| `x = f.join(i, n) << sh` | `Joined(x, f, i, n, sh)` |
| `x.low_of(w, sh)` | `Low(x, w, sh)` |
| `v.quarters(a, b, c, d)` | `Split(v, a, b, c, d)` |
| A hypothesis that mentions no word | A guard, decided through `Decide` |

Where the build differs from the sections above, for now:

| The doc writes | Built |
|---|---|
| `swap_twice::rule` | `swap_twice_entry.rule`: a member cannot attach to a theorem |
| `x.nat()` | `x.toNat()` |
| `f: Buffer` | `f: BufferNow`: `Buffer` is the source language's buffer declaration |
| plans name rules by key, `rules()` goes | a rule registers itself and a user's rule joins the table, but plans still name a rule by its place: the library's first, then the registered ones in key order |
