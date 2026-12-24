**60. Should the arms of a `match` change the hypotheses without being asked?**

```heather
theorem pred_lt(n: Nat, h: 0 < n): n - 1 < n { match n { Zero => by omega, Succ(k) => by omega } }
```

Today `h` still speaks of `n` in each arm, so the first one fails, and one writes `match n generalizing (h)`. *Recommended:* yes, for every hypothesis that mentions the value. `generalizing` stays as a word that does nothing new.

**61. Does a map carry the proof that it is well formed?** (a) Yes, as a field: the laws need no premise, and nobody can build a broken map. (b) No: each law asks for `WBCached(o, t)`. *Recommended:* (a). The old library did it, and the laws for users get short. It has to be decided before thread 148 starts, since all trees and tries follow it.

**62. How does one write generators and tactics in Heather?** Quoted code is gone by your decision. *Recommended:* an ordinary function that returns `Tac` of a list of declarations. A small tactic of this kind already runs, and the kernel checks what comes out, so nothing new has to be trusted.

**63. Does the old theory of the K0 kernel come back?** It was 23 files with 1,773 theorems (`k0_domain_*`, `k0_lr_*`), among them that `A → B = C → D` gives `A = C`. Files that need it are still in `lib/c0` with nothing to supply it. The plan for the move says not to carry such proofs along. *Recommended:* don't port it. Prove these facts for K1's own rules, with the old model as a pattern, and delete what stands on nothing.

**64. Export to Lean soon, before the rest of the area?** *Recommended:* yes, Lean first. K1 is closer to Lean than the old kernel was, and an outside check is worth most just after a new kernel.

**65. What are the old examples and showcases for?** None of the 33 programs in `docs/showcase` checks, nor do many in `examples/`. *Recommended:* delete those that nobody brings back within the notation work, keep a list of what each one showed, and let the test run check the rest.

**66. May a file say that something must be refused?**

```heather
failing "only when both sides compute" { theorem wrong: 1 = 2 { Refl() } }
```

The old library had 1,428 such places, and today refusals can only be tested in Rust. *Recommended:* yes, after errors no longer stop a check (number 1 of the list).

**67. What does a program without an end mean?** There are two designs: (a) a tree of results, `CoTree<B>(E)`, which you agreed to on 2026-10-31. (b) `Run<S>`, which shows the state at each step, from the design for files and the terminal. They answer different questions. *Recommended:* `Run` for a `while` without `decreases`, such as a server, and `CoTree` for a `partial fn` that calls itself and returns a value. Until then `partial fn` is an error.

**68. Is interaction trees still a focus?** It is the third area and most of its milestones are done. What is left (`main` with files and arguments, a theorem about a whole program) is now part G of the compiler. *Recommended:* make it "steady", move the open work to `nc-programs`, and put mathematics third.

**69. May these four small ideas be closed?** `value |> prepare |> finish`, `Result<T, enum EOF | Unexpected(Char)>`, `type WellFormed(d: D) = …` for a function that returns a type, and `instance Default<Nat> ⟨0⟩`. *Recommended:* yes. Each saves a few characters, and nothing in the library waits for one.
