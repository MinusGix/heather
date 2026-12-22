# The native compiler

This is the main reference for Heather's compiler to x86-64. Part 1 is the whole
design on two pages. Part 2 has a section for each piece, to be filled in as we
settle it. Part 3 has the order of work and the open questions.

Each section in Part 2 is marked:

- **Agreed**: Minus has decided it.
- **Proposed**: my recommendation, not yet discussed in detail.
- **Open**: needs a decision or an experiment first.

Status on 2026-12-22: nothing here is built yet, except the machine model, `bv_decide`
and a [checked sketch](../../examples/compiler-sketch/sketch.hthr) of the central ideas.

---

# Part 1: the design in short

## 1. What we want

You write an ordinary Heather function and prove things about it. You ask for
machine code. You get a file whose exact bytes are proved to do what the function
says, on Rattle's model of an x86-64 processor.

The code should be fast enough that nobody has to choose between the proved version
and the fast one. When the compiler misses something, you can teach it, by proving a
theorem.

## 2. The path

There is **one path**. Every program takes all of it.

```
  a Heather function
        │   reading it: tied to the function by proof
        ▼
  the intermediate language (§6)  ◀──┐
        │                            │ optimizations (§9)
        │                            │ each result carries its proof
        ├────────────────────────────┘
        │   choosing registers, stack slots and instructions (§10)
        ▼
  x86-64 instructions
        │   Rattle's encoder (§11)
        ▼
  the bytes in the file (§12)
```

The previous compiler had two front ends and two intermediate languages, and one of
each stayed long after it should have gone. We don't start a second one here. A new
kind of program extends this path, or it waits.

## 3. The ideas that carry it

**One language.** The source is ordinary Heather, not a separate dialect for programs.
`owned` adds a check and gives the compiler facts. It doesn't change what a function
means or which compiler it goes through.

**The compiler is a Heather function, proved correct once.** No person writes a proof
for each program, and no part of the compiler is trusted because it is written in Rust.

**Every result carries its proof.** A pass doesn't return a new program. It returns a
new program *together with* a proof that it computes whatever the old one did. The
next stage never has to ask whether to believe it.

**There are two ways to get that proof, and one type for both.**

| | Proved algorithm | Tested suggestion |
| --- | --- | --- |
| How | prove once that the algorithm's result is always right | anything suggests a result, and a proved test accepts or refuses it |
| Test on each program | none | yes |
| Can it fail? | no, that is part of what is proved | yes, and then the old program is kept |
| Good for | what we ship: rewriting, removing dead code, register choice | solvers, experiments, expensive searches |

The rest of the compiler can't tell them apart. A tested pass can become a proved one
later without changing anything around it. A guess about *speed* never needs a proof
in either case: a bad cost estimate gives slower code, not wrong code.

**An optimization is a theorem.** Someone who knows a type's algebra states an equation,
proves it, and marks it. The compiler then uses it everywhere, including in other
people's programs. Many of them are one line, with `bv_decide` as the proof.

**The intermediate language means what the source says, by computing.** Its meaning is
a Heather function that reduces to the original. Relating the two should then need no
real proof. This is the part that was most painful before, and
[the sketch shows it working](#7-reading-a-function).

## 4. What a user can rely on

For a function `f` that is exported to C, the final theorem should say:

> Load these exact bytes. Call this symbol by the System V rules, with arguments that
> meet the stated conditions. Then **every** run of the machine model reaches the
> return address. The result is `f` of the arguments, memory has changed only where
> the contract says, and the registers a caller expects to keep are kept.

"Every" matters. Rattle's machine is a relation: several outcomes may be allowed at
one step, for example for a flag that the manuals leave undefined. The previous
theorem said that a good run *exists*. That was enough for a machine with one possible
run, and would be too weak here.

What still has to be trusted is [listed in one place](../trust-base.md): the kernel,
the machine model, the statement itself, and whatever loads the file. The compiler,
its optimizer, the solver and GCC aren't on that list.

---

# Part 2: the pieces

## 5. The source

**Agreed:** ordinary functions, one front end.

**Which functions compile.** Any function whose types have a machine representation and
whose recursion the compiler can turn into loops or calls. Proofs and types are erased.
A function outside that is refused, and the message names the first expression at fault.

**Asking for code (open).** The simplest answer is that nothing in the source changes, and
`heather build file.hthr --export f` works for any function. A library also wants to
publish code that others call. I lean towards a value `Compiled(f)` that a library can
export like any other definition, and no new kind of `fn`.

**Representations (proposed).** A spec type and its layout in memory stay separate, as
in [the earlier design](datarepr-design.md). `Nat` is the important case, since no
register holds every number. There are three honest ways out:

- The source uses `u64` or another word type.
- The source uses `Nat` and there is a proof that the values fit.
- `Nat` is given a multi-word representation.

The compiler never silently wraps.

**What a function arrives as.** This is how the elaborator hands over ordinary code:

- `while` and `for` in `f` are the library's one loop
  ([`Loop`](../../lib/std/core/loop.hthr)), named `f::loop`, with the equation `f::loop_eq`.
  A loop inside a loop is a `Loop` in the other one's step.
- Recursion with `decreases` keeps its own form, even if it is really a loop. As a `Loop`
  it would cost the kernel over twice as much per step, and it would prove no more by `Refl()`.
  Its equation `f_eq` is enough to show that it equals a loop: `Loop::repeat_unique` for a
  body that is one `if`, `Loop::unique` for any other. So the reader needs one theorem for
  both ([loops.hthr](../../examples/first-steps/loops.hthr) has such a proof).
- `owned fn` and `runtime fn` are accepted and ignored. They should be refused until
  they mean something ([issue](../../issues/owned-fn-ignored.md)).

## 6. The intermediate language

**Proposed**, with a small version checked in the sketch.

**Typed and scoped by construction.** A variable is a pointer into the list of values in
scope, with its type. A program that reads a missing value, or a flag as a word, can't
be written down. So no pass has to prove that it didn't create one.

```heather
inductive Var: List<Ty> → Ty → Sort {
    here(ts: List<Ty>, t: Ty): Var(Cons(t, ts), t),
    there(ts: List<Ty>, t, u: Ty, x: Var(ts, t)): Var(Cons(u, ts), t)
}
```

**A routine is one round.** Its body names values, branches, and ends in one of two ways:
answer, or go round again with new values. Straight-line code is a routine that never goes
round again, so a loop needs no separate form and no separate proofs.

```heather
inductive Body(state: List<Ty>, answer: Ty): List<Ty> → Sort {
    done(…),      // answer with this value
    again(…),     // start the next round with these
    set(…),       // name the result of one operation, then go on
    branch(…)     // two ways on
}
```

**Loops inside loops (open).** With that form, an inner loop is a call of another routine.
It should not cost a real call. I lean towards placing a routine that is used once inside
its caller, with registers chosen for both together. The alternative is a loop form that
nests. Compare them on `memmem` or a sort before deciding.

**Memory (proposed).** A buffer is a value: the meaning takes a list of bytes and gives
back a list of bytes, and never mentions an address. An address appears only in the
theorem that ties the language to the machine. This is the earlier design's best idea
about memory, and it should stay.

**Meaning.** A Heather function by recursion on the body. A round is total. Going round
is counted, and a program computes `f` when some number of rounds gives `f`'s answer
(`Computes` in the sketch). Effects, partial programs and calls that may not return need
more than that. See §14.

## 7. Reading a function

**Proposed**, and the result I was least sure of beforehand.

An untrusted reader turns the elaborated function into a body, along with the proof that
the body computes the function. The previous compiler needed dozens of library files for
such proofs, by code shape: a file for windows, one for guarded arrays, one for heaps. The
aim here is **one theorem per control form, and `Refl()` for everything else**.

In the sketch, the whole proof for a loop with a test, a subtraction and an addition is:

```heather
theorem code_is_step(s: Vals(state())): once(…, code(), s) == next_of(…, step(s)) {
    match s {
        MkPair(i, rest) => match i {
            Zero => Refl(),
            Succ(j) => Refl()
        }
    }
}

theorem code_computes: Computes(…, code(), Loop::run(adding())) { loop_computes(…, code_is_step) }
```

`loop_computes` is proved once, for every loop and every body. A wrong body is refused at
the case where it goes wrong.

What the sketch does not show: words instead of `Nat`, memory, calls, loops inside loops,
and tests that the source writes as a proposition. The first two are the next experiment.
If the proofs stop being `Refl()` there, we change the language's meaning and not the proofs.

## 8. Results that carry their proofs

**Agreed** in principle. The types below are checked in the sketch.

```heather
// A new body, and the proof that it computes whatever the old one did.
record Improved(state, answer, old) {
    body: Body(state, answer, state),
    keeps: (f) → Computes(state, answer, old, f) → Computes(state, answer, body, f)
}
```

A pass takes a body and gives an `Improved` one. From that alone:

- **`after`** runs one pass and then another. The proofs join by themselves.
- **`best`** tries two passes and keeps the result that some measure prefers. The measure
  can be anything, and there is nothing to prove about it.
- **`searched`** turns any search and a proved test into a pass. A bad suggestion, or none,
  leaves the body alone.

Choices that a later stage relies on have the same shape:

```heather
// A register assignment, a frame layout or a branch size, with the proof that it is legal.
record Chosen<W>(Legal: W → Sort) { value: W, legal: Legal(value) }
```

The stage that writes instructions takes a `Chosen` register assignment. A proved allocator
builds one directly. A graph-colouring solver goes through a test. The stage itself holds
one proof and performs no check.

**A proof saves the test, not the computation.** To say that a file holds these particular
bytes, someone has to work out what the compiler returns, and today that is the kernel.
So there are two separate costs, and a proved algorithm can still choose the cheaper way:

| | Kernel runs it | Something else runs it, the kernel tests the result |
| --- | --- | --- |
| Proved algorithm | no test needed | allowed, if testing is cheaper than running |
| Heather search without a proof | allowed, and then tests as well | allowed |
| Outside program, such as a solver | not possible | the only way |

A rewriting pass is cheap to run, so run it. An allocator that tries many orders may be much
cheaper to test. In both cases, having the proof means that the compiler **can't fail** at
that stage, which a test alone never gives. Later, once the compiler can compile itself,
running it natively is a third way, with its own [trust question](#12-the-bytes-in-the-file).

**Succeeding is part of the claim.** For the stages we ship, we also want: every program in
the supported set gets code. "Supported" has to be something a user can see in the
program. It can't mean "the compiler didn't refuse".
[The earlier note](proving-the-compiler-design.md) argues this well.

## 9. Optimizations

**Agreed:** they are theorems, and anyone can add them. The interface is proposed.

**Rules.** The usual kind is an equation, with conditions if it needs any:

```heather
rule theorem clear_bits(x, y: BitVec(64)): x - (x & y) == x & (x ^ y) { by bv_decide }
```

This theorem checks today. The word `rule` doesn't exist in K1 yet. The author sees an ordinary
theorem, and the compiler reads both sides into its own operations. A hypothesis, such as
`k < 64`, is a condition that needs a proof wherever the rule is used.

In the sketch, `everywhere` turns *any* rule into a pass, by one proof about all rules. Its rules
look at one operation at a time. A real rule, like the one above, has to look through several,
so the pass must also carry what each name in scope is known to equal.

**Facts.** Many rules need something to be true here: this index is below that length, this
word is below 2^32, these two buffers don't overlap. A fact is a proposition with a proof.
It can come from:

1. what the program has already tested on the way here
2. an analysis that is proved once, such as ranges
3. a theorem that the programmer or a library has marked
4. a tactic with a limited budget: `omega`, `bv_decide`

If none has it, the optimization doesn't happen, and the compiler can say which fact would
have allowed it. That report was one of the best things in the old design. It turns "why is
this slow?" into a statement that you can go and prove.

**Loops.** Moving work out of a loop, keeping memory in registers, strength reduction and
unrolling are one theorem with different choices: the new loop's state is *related* to the
old one's, and each round keeps the relation.
[The table in the earlier design](optimizer-design.md) still applies.

**Order and cost.** Which rules to try, and in what order, is a plain Heather function with
no proof. Two things to settle by experiment: rewriting until nothing changes against
keeping all variants at once (e-graphs), and how much of the old
[processor cost model](performance-models-design.md) to bring back.

**Whole functions.** "Use this fast version instead of that clear one" is also a theorem:
`fast == clear`. It should go through the same mechanism.

## 10. Registers, stack and instructions

**Proposed.**

**Register choice** produces a `Chosen` assignment (§8). *Legal* means that two values
needed at the same time never share a place. We ship a proved allocator. The library
already has [one](../../lib/std/sys/regalloc.hthr), and it shows a useful middle way: a scan
suggests places, then a proved *repair* moves any clash to the stack. The result is proved free
of clashes whatever the scan suggested, so it can't fail. What is still missing is a proof that
the scan never needs the repair, which would let us drop it. Better scans can go in front of the
same repair at once.

**Instruction choice** goes from language operations to x86 instructions. Each choice is a
small theorem about that instruction, so it extends the way rules do. Which instructions may
be used depends on the processor: a proof that the target has BMI2 is a fact like any other.

**The stack.** Frame sizes are computed. A program without recursion has a known maximum, and
a caller's promise of enough stack is a condition in the contract. Recursion of unknown depth
needs a guard and a defined way to stop, as [before](../language/ownership-design.md).

**Vector instructions** are in the machine model from the start. The language should leave room
for vector values, even though the first version won't have them.

## 11. The machine underneath

**Agreed:** all of [Rattle's model](rattle-x86-model-design.md), never a reduced copy.
The layers are proposed.

The full model has several processors, store buffers, page tables, interrupts and guests. A
compiler proof can't mention all that at every step. So there are layers, each proved from
the one below:

| Layer | What it says | Proved |
| --- | --- | --- |
| Full machine | Rattle's model | given |
| One thread's view | registers, and bytes at addresses. A load sees this thread's own latest store | once |
| Instructions | what each instruction we emit does to that view | once per instruction form |
| Blocks and loops | how those combine | once |

**The second layer is the first thing to build.** Its assumptions have to be stated openly:

- the pages the program uses are mapped, and stay mapped
- no other processor or device writes this thread's memory
- an interrupt returns with everything as it was

A program for one thread is then a program under those assumptions. Threads later mean a
weaker assumption and another layer, not another machine.

**Encoding.** We use Rattle's own encoder and decoder. That they agree is one of upstream's
12 theorems. Its statement is translated and its proof isn't, so either we port that proof or
the kernel decodes the bytes we emit.

**Tactics.** Each layer needs a tactic to match: stepping through an instruction, reading memory
after writes, deciding whether two ranges overlap, and `bv_decide` for the words.

## 12. The bytes in the file

**Open**, and more interesting than it looks.

The theorem should name the literal bytes. There are three ways to get there from "the compiler
is correct":

1. **The kernel runs the compiler.** Simple, with nothing new to trust. The cost is the kernel's
   speed. This is where to start.
2. **The kernel tests each stage's result**, which an untrusted evaluator worked out first. The old
   compiler did this. It was faster than running everything, but it produced large certificates:
   more than 7 MB of source for one of them.
3. **The compiler, compiled by itself, just runs.** Fast enough for daily use. The claim then
   rests on the correctness theorem and on having compiled the compiler correctly the first time.
   It needs its own entry in the trust base.

I'd use 1 everywhere it's fast enough, and 2 for single stages where it isn't, one at a time and
with a measurement. 3 comes with self-hosting.

The rest of the file (sections, symbols, start-up code) belongs to the claim too. The first target is
an object file with one exported C function, then a static program for Linux.

## 13. Ownership

**Agreed:** one compiler, with ownership as a source of facts. The details are proposed.

In Heather, updating a list gives a new list. The machine wants to change the buffer in place. That
is correct when nobody looks at the old value again. So "in place" isn't a different meaning. It is
an optimization that needs a fact.

- **Inside a function** the compiler can usually see for itself that the old value isn't used again.
  No annotation is needed.
- **At a boundary** it can't, so the signature says it: this argument is lent to be changed, that one
  is only read. `owned` checks that callers and body keep to it, and gives both sides the fact.
- **If the fact is missing**, the compiler refuses and names the second use. It doesn't silently copy.

The old checker has a [soundness proof](../language/ownership-design.md) that took a long time to get
right. Port its rules and its local invariant, and use its list of found bugs as tests. Its roughly
sixty `owned_pin_*` files tied code shapes to their source, and §7 should make them unnecessary.

## 14. Effects, calls and recursion

**Open.** The first targets are pure functions over memory they are lent, so this can wait, but §6
shouldn't rule it out.

- A routine that calls another needs the other's contract, not its body.
- Recursion that isn't a loop needs a stack bound or a stop (§10).
- A program that reads and writes files means an interaction tree. The library has those, and
  the old compiler proved `wc`, `tr` and others against them.

## 15. Other languages later

The [compilation vision](../compilation-vision.md) wants regular expressions, parsers and restricted
dialects to have their own compilers. They fit here as programs that *produce* the intermediate
language, with a proof, just as §7 does. They share everything below it.

---

# Part 3: getting there

## 16. Order of work

| | Step | Done when |
| --- | --- | --- |
| 1 | **One thread's view of the machine**, with its assumptions, and a few instructions on it | a hand-written `memchr` is proved against the full model |
| 2 | **The language and its reader**, for words and one lent buffer | `sum` and `memchr` are read from ordinary Heather, and their proofs stay as small as §7's |
| 3 | **Down to bytes**: a proved linear scan, instruction choice, an object file | `sum` and `memchr` run from C, with the theorem in §4 about the file's bytes |
| 4 | **Rules**: `rule theorem`, facts, and the report of missing facts | a rule in a user's own file improves their code, and a wrong one is refused |
| 5 | **Writes and ownership** | CRC-32 with its table, and an in-place sort |
| 6 | **Loops and cost** | within 10% of `gcc -O2` on those programs, without vector instructions |
| 7 | **Calls, effects, programs** | `wc` as a static Linux program |

Steps 1 and 2 don't depend on each other and can run at the same time. Before step 3 we should
stop and read this document again.

## 17. Keeping it small

The old native code was about 252,000 lines, and ownership another 117,000. Much of that was the same
idea proved again for another shape of code. These are my suggestions for noticing it early:

- **A second file that does the same job for another shape is a warning.** Stop and find the
  general statement.
- **One language, one front end.** An experiment that needs its own lives on a branch.
- **A stage is replaced, not joined by another.** The change that adds the new one removes the old.
- **Stop and rethink at 25,000 lines** for steps 1 to 5 together.

## 18. What we take from the old compiler

It still builds from the tag `legacy-final-2026-12` and works, so it is also a reference to test
and measure against.

| Take | From |
| --- | --- |
| Buffers as values, addresses only at the machine | [compilation vision](../compilation-vision.md) §2.5 |
| A result paired with its proof, rules as theorems, facts on request, one law for loops | [optimizer design](optimizer-design.md) §4–6, §12 |
| Register choice as a suggestion that is tested | [register allocation](native-register-allocation-design.md) |
| Success as part of the claim | [proving the compiler](proving-the-compiler-design.md) |
| The ownership rules, the invariant, and the bugs found | [ownership design](../language/ownership-design.md) |
| The processor cost model | [performance models](performance-models-design.md) |

| Leave behind | Why |
| --- | --- |
| Two front ends, two intermediate languages | the second one never went away |
| A proof file for each code shape | §7 |
| Sixteen files for variants of the C calling adapter | describe the convention once, as data |
| Certificates generated as megabytes of source | §12 |

## 19. Open questions

In the order they start to matter. My preference comes first.

1. **How is code requested?** `build --export` for any function, and `Compiled(f)` for libraries (§5).
2. **How do loops nest?** Routines used once are placed inside their caller (§6).
3. **What exactly may we assume about the operating system** in the single-thread layer (§11)?
4. **Port the proof that Rattle's encoder and decoder agree, or decode in the kernel?** Decode at first (§11).
5. **What is a rule allowed to look at?** Operations on values first, memory after that (§9).
6. **Rewriting to a fixed point, or e-graphs?** Start with rewriting and keep the interface neutral (§9).
7. **How is a stage's result named in the theorem?** The kernel runs it, until that is too slow (§12).
8. **When does ownership become visible in signatures?** At step 5, not before (§13).
