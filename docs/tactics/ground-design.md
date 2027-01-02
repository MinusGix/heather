# `ground`: goals that follow from what is known

`by ground(…)` proves what follows from the facts at hand by evaluation, rewriting,
case splits and linear arithmetic. It was made for the proofs translated from Rattle
([the x86 port](../native/rattle-x86-port.md)), where most steps are of this kind.

```
import std::tactic::ground;

theorem pick(f: Nat → Nat, b: Bool, h: f(0) == 3): (if b { f(0) } else { 3 }) == 3 { by ground() }
```

If it fails, it shows what is left in the first case that it can't prove:

```
ground: can't prove `m + 2 <= n`
  m < n
```

`lib/std/tactic/ground/tests.hthr` has a theorem for each thing that it does.

## Arguments

| Argument | Meaning |
| --- | --- |
| `f(x)`, `h` | A fact. Hypotheses and `let`s in scope are used without being listed. |
| `h` with variables, `(x: A) → p(x) == q(x)` | A rule. It rewrites wherever its left side fits. Only listed ones are used. |
| `h` with variables, `∀ x: A, P(x) ↔ Q(x)` | A rule for claims. Where a fact or the goal says `P`, it says `Q`. The hypothesis of an induction is often one. |
| `-h` | Use the equation or the `↔` from right to left. |
| `f` | A function to unfold. Others stay closed, unless they only tell a few cases apart. |
| `then = p` | Rewrite the goal first, then take `p` as its proof. |
| `at = p` | Rewrite what `p` proves, and give that. |

`ground` doesn't guess which functions matter. "can't prove" about a call that you know
the value of usually means that its name isn't listed.

## How it works

1. **Close the terms.** Local variables become constants that nothing solves. A term
   then means the same in every branch, so equal terms have equal IDs and what was
   computed for one is kept. This includes the type of a neutral term before
   evaluation and the numbers a claim mentions. Evaluating the type can still
   depend on the branch. A term without metavariables cannot mention an
   assumption of a branch.
2. **Evaluate** (`evaluate.rs`). A call stays as written until its function is listed or
   can take a step on its argument. Every step is a conversion, so it needs no proof.
   For a projection, try to find the constructor and take the field before evaluating
   its siblings. For a match on a parameter, try that parameter first. Put the
   parameters and fields into the selected arm together. If the arm returns a
   function, apply the arguments after the match in order, leaving them unevaluated
   until needed. For recursive matches, do this when the caller supplied
   arguments after the parameters. Otherwise use the ordinary recursive
   evaluator. If the call stays, evaluate the other arguments too, so the
   whole call can match a rule. Repeated substitutions into the same body
   can share their result. The key counts how many variables move down and
   includes the arguments that occur in the body. No branch-specific facts
   are used in this substitution.
3. **Learn** (`learn.rs`). Each fact is evaluated, rewritten and taken apart. An
   equation between constructors gives one for each field, or a contradiction. `(a && b)
   == true` gives both halves. A test `beq(a, b) == true` gives `a == b` if its type
   has a `LawfulEq`. An implication is used once its condition is known. The condition can be made of `∧`, `∨`
   and `¬`: `¬(p ∧ q)` is known if `¬p` or `¬q` is.
   For a long queue, [watches.rs](../../crates/elab-v2-arena/src/tactics/ground/watches.rs)
   indexes the terms a fact or equation may depend on. A new equation wakes
   candidates in insertion order. Each candidate still has to mention the left
   side or wait for it. A new dependency can invalidate the index, and no
   index survives a pass through the queue or a case split.
   When looking for a call to reopen, [blocked.rs](../../crates/elab-v2-arena/src/tactics/ground/blocked.rs)
   remembers which terms contain a stuck call. A negative answer covers
   every descendant, so recording a stuck call under such a term must
   invalidate that answer. Returning from a branch clears these answers
   whenever it clears the calls. Unfolding a proposition up to its first
   connective uses only definitions, so branches can share that result.
   There is also a shortcut when trying the facts as written.
   [The equality graph](../../crates/elab-v2-arena/src/tactics/ground/links.rs)
   connects the two sides of each equation at its exact type. It finds a
   shortest path in the order of the facts and joins its proofs in a balanced
   tree. If most links point back, it proves the chain in the other direction
   and turns the whole proof once. For `f(a) = f(b)` with `f` a local function
   of fixed result type, one `J` lifts a path from `a` to `b`. Dependent
   applications go through the usual rewriting. The graph belongs only to
   that set of facts. When a supplied conjunction can complete a path,
   project its two fields before reducing either endpoint. For example,
   given `a = f(1000000)` and `f(1000000) = b ∧ b = c`, the proof of
   `a = c` needs no evaluation of `f`. Visit each conjunction at most once.
4. **Rewrite** (`rules.rs`). Equations replace their left side everywhere. Listed rules
   are matched up to evaluation. The head of a call rules out unrelated functions.
   Rules with a variable in that position keep their place in the order of the search.
   While only the goal changes, a subterm already checked for rewrites stays
   checked. Learning new facts starts a new search.
5. **Arithmetic** (`numbers.rs`). Claims about numbers go to `omega`, the ones closest
   to the goal first. A few small numbers are tried before, since most claims that don't
   follow fail for one of those. If the claims don't suffice, `model.rs` looks for numbers that show it,
   and tries those again in the next branch. When a sum occurs twice,
   collecting its unknowns visits the sum only once. Each side of a claim
   keeps its arithmetic in dependency order. A trial value for `x` in
   `twice(twice(x))` needs two additions even when `twice(x)` means `x + x`.
   The same sharing holds when estimating the effect of changing `x`.
   To divide a sum by a constant, pass its coefficient to both children.
   Visit parents first, so the weight of a shared part includes every use.

   Repeated calls can also cost the small kernel a tree of conversions.
   Before opening them, `order.rs` tries a proof for arbitrary numbers.
   For example, to compare two nests of `twice`, prove the inequality
   between the inputs, then prove once that `x ≤ y` implies
   `twice(x) ≤ twice(y)`. Bind that proof at its folded type and use it
   at every layer. A strict comparison needs a proof of the strict step.
   For division, try keeping just enough of each summand to prove the
   claim, as in `twice(twice(u)) % 4 = 0` for every `u`. These attempts
   share the allowance for a quick calculation. Failure leaves the usual
   search available.
6. **Find witnesses** (`witness.rs`). See below.
7. **Split.** What remains waits for a value: the `b` in `if b { … }`. `ground` picks
   the one closest to the goal, with the fewest cases, that most depends on, and
   proves each case. If several tests compare a match with different constants,
   the first search can split on the input to the match to decide them together.
   It also considers a negation derived from the given facts. Splitting on
   its test can rule out a branch before a more expensive search begins.
   What one branch showed is kept with the assumptions that it used
   (`lemmas.rs`), so the others don't have to find it again.

**What an `∃` speaks of.** `h: ∃ x, P(x)` says `P(h.witness)`. In a goal, each `∃` gets an unknown, also those further
inside, and then the parts of the goal say what they are. From `w = u ++ v`, `R(u, a)` and `S(v, b)` follows

```heather
∃ x: A, ∃ y, z: List<T>, w = y ++ z ∧ R(y, x) ∧ ∃ c: B, a = x ∧ S(z, c)
```

- An equation leaves no choice: `a = x` says that `x` is `a`, in all parts.
- Then comes the part with the fewest unknowns, compared with everything known: `R(y, a)` fits `R(u, a)`, so `y` is `u`.
  Several facts can fit, and each is tried.
- If nothing fits a part such as `[c, ..t] = y ++ z`, `y` is `[]`, or starts as the other side does.
- Of the answers, the one that leaves the fewest parts unexplained is proved first. All `∃` of the goal take their
  witness from the same answer.

At most 64 answers are looked at, and 8 are tried. A wrong one costs time and proves nothing.

The state of a loop is read in the same way, if the loop keeps something: it is the variables with a proof about them.

Before all that, it looks at the claims as they are written (`unopened`). If the goal is among them, or
`omega` can prove it from those about numbers with every call as an unknown, nothing has to be opened. So
`f(x) < 5` and `5 <= f(x)` contradict each other without a look at `f`.

For a closed goal such as `0 < 8`, `ground` can try a proof before entering the context.
Even with variables, it tries to close the goal from the listed facts without splitting
into cases. Next it uses the claims in scope and opens fields of records mentioned
in the goal or given facts. The full search puts back the other fields in context
order. Even a record that the goal never mentions can hold the proof. When the
goal itself is expensive to compute, try all the fields before computing it again.

**What isn't known yet.** In `f(_, by ground, h)`, the type of `h` may tell what the first
argument is. If the goal still depends on it, the bare tactic waits. A failed search
keeps the first dead end as terms and prints them only if a diagnostic is needed.
A listed fact can have holes of its own, as in `ground(both(_, h))`. They stand for
anything. A hole from around the call is different: something else will fill it, so a fact about one is an error, and
the call is tried again later.

**Where an equation can't be used.** In `f(p.fst, p.snd)` the second part can be a claim
about the first one. Replacing `p.fst` alone would give a term without a type. So a part
stays in a call while another argument, that isn't replaced with it, mentions it in its
type. `is_fixed` in `ground.rs` decides that.

## What you trust

Only the kernel. `ground` builds an ordinary proof out of `J`, recursors and the
theorems in `lib/std/tactic/ground.hthr`, and the kernel has no rule for it. A bug makes
a proof fail. It can't make a false claim pass.

When explaining a refusal, the elaborator checks the goal with its surrounding
binders, then checks the proof against that goal. If the goal checks and the
proof has the wrong type, the diagnostic names `ground`. A limit on the
kernel or an unfinished goal gives no reason to blame the tactic. Successful
declarations skip this extra check.

## Limits

- It does no induction. Use a recursive theorem, and list the call for the smaller value.
- It uses `∀ x, P(x)` only as a rule, if it is listed.
- A proof that only passes two parts on can be cheaper by hand. If the parts compute, as in `w = spelled([c]) ∧ P(c)`,
  `ground` can come to open what `λ ⟨c, is, p⟩ => ⟨c, is, h(c).mp(p)⟩` never looks at, and the kernel computes it again.
- It finds a witness that some fact or equation has, and doesn't calculate one: for `∃ k, n = m + k` from `m <= n`,
  write `⟨n - m, by omega⟩`.
- 3000 splits, and as much evaluation as one declaration may use, for each `by ground`.
  A list or a number is taken apart at most three times on the way to one case.
- Products of variables are atoms to it.
- **Large goals:** do the first split yourself with `match`, or prove the step with
  variables in place of the big terms as a small theorem. `ground` looks at every part of
  a goal, also those that don't matter.
- **To choose one branch of a big `if`** with `h: b == true`, a plain term is much
  cheaper: carry the proof of that branch along `h` with the motive
  `|c| (if c { p } else { q }) == r`. The x86 proofs do this with `Path::carry` from
  `lib/x86/Proofs/Laws.hthr`.
