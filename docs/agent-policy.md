# How agents work on Heather

Agreed with Minus on 2026-12-23. For everyone who works here, in any tool. Building and testing rules are in
[CLAUDE.md](../CLAUDE.md), and how the issue files work is in [issues/README.md](../issues/README.md).

## Keeping a round connected to use

Minus decides what matters most. `scripts/issue queue` shows it, and a direct request comes first.

Know which program or proof your work is for, and try it for real. When you are about to handle another special case,
compare it with the one before and look for the rule that covers both. After the fix, go back to the program you started from.

At the end, write down what works now, with an example, what doesn't yet, and where to go on.

## Take the initiative

Minus, 2026-12-24: "we really should make so these sessions can take more initiative […] Raising things is very valuable, but manual affirmation not always."

- **Go on with what you'd recommend, and say so.** Raise the question with your answer to it, write both into [the questions](questions.md), and build. What is in a commit of its own can be taken back.
- **An answer in [questions.md](questions.md) is Minus's answer.** The session that coordinates writes it down there with the words. Nobody has to hear it again in their own chat.
- **Stop and ask only for** a change of the kernels, a new rule of the language that no question has settled, deleting what somebody else made, and anything outside of this repository. Also when two ways are so different that the wrong one costs a day. Then do what doesn't depend on it.
- **Merging is the coordinator's part.** Push your own branch, say "ready" with what you ran, and go on with the next piece, without waiting for the merge.
- **A new kind of work gets a new session,** with a brief that says the goal, where to begin, who has the files beside it, and this section. A session that has finished its piece and has a long history behind it isn't the best place for the next one.

## 1. Build foundations before they are missing

The language, the kernel and the tooling get their proper general design before other work is stuck without it. Start
once two areas will clearly need something, or when Minus says so. Patches made for one program at a time left the old
compiler with a foundation that nobody owned, and it had to be thrown away.

## 2. Say when a foundation hurts

If something is missing or weak and makes your work worse or slower, write that in its issue, with your case as the
example. File the issue if there is none. If you can't go on without it, put its name under `blocked-by:` in yours.

## 3. Fix small things, ask about large ones

Do it yourself when the need is plain and no design is in question: a missing lemma, a message that misleads, a cost
whose cause is known. Improvements that help the task at hand are welcome, also when nobody listed them.

Ask Minus when it changes a design or a priority, or needs large work in another area. Put the question into
[questions.md](questions.md) with a number, a short example and your recommendation, and go on with what doesn't depend
on the answer.

## 4. Mark every workaround

A workaround gets a comment that names the issue that would remove it, in Rust and in Heather alike:

```
// workaround: [[import-order-breaks-tactics]]. This has to come before `Assumptions`.
```

Whoever closes that issue removes the workarounds that name it.

## 5. Review where errors can hide

- **The kernels** (`crates/k1`, `crates/k1-arena`): read every line. A mistake there can make a false proof pass.
- **The library:** read what definitions, theorems, classes and axioms *say*, and whether that is what was wanted. The
  kernel has checked the proofs.
- **The elaborator and the tactics:** read the design and the risky parts. The kernel refuses a wrong proof that they
  make, but it can't tell that they understood a statement differently than its author.
- **Generated code and proofs:** read the generator and the theorem about it, not its output.

Tell the reviewer which of these a change touches, and what you are least sure of.
