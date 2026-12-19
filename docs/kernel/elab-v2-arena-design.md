# A declaration-local arena for elab-v2

Proposal against `def72bcab`. Keep K1's rules and declaration wire unchanged.
Give each declaration (one mutual block counts as one) a private builder.
Publish only checked roots and surface metadata. All line counts here are
physical lines including comments and tests.

## What the prefix fixes teach us

Under `crates/elab-v2/src/`, `solve.rs` is 68,373 bytes, 1,583 lines.
The test module starts at line 961 (including its attribute). Production
also pays for universes, synthesis, assignment, conversion, diagnostics and
deferred search. The five review rounds around solved prefixes are the
motivation for changing representation. The visible Git trail includes
metering (`bec4200b6`), lambda and alias prefix reuse (`3fd64843c`),
propagating the flag instead of rescanning (`0979115e4`), iterative indirect
heads (`39967d989`) and invalidating bare aliases after argument consumption
(`79b5c1901`).

The “Zonker” here is `MetaStore::walk_inner` with `Zonked.ordinary_app`.
`named_term` encodes a hole as `Const(!i, [])` applied to its creation
context. Walking each shared prefix from scratch makes a spine of length n
queried at all n prefixes quadratic. Caching just the rebuilt syntax loses
the distinction between an ordinary application and a solution that can
consume another argument. For `?m := λx. λy. x`, caching `?m a` must still
let `?m a b` yield `a`. An alias that later consumes `b` cannot inherit
the result for the bare head. The current walk gathers spines, substitutes
telescopes, tracks leftovers and clears tentative alias lists.

`lib.rs` (312 lines) uses address and binder depth in `Walk`. The longer-lived
solver cache retains `_input` against address reuse. Every cloned K1 expression
handle increments an Arc count. Precisely, `crates/k1/src/expr.rs` (309 lines)
wraps Node, hash and loose bound in `Arc<Data>`. Its custom iterative Drop
already avoids recursive destruction. Flat storage removes that ownership
work inside elaboration. Changing keys alone leaves the prefix problem intact.

## Builder and solver invariants

Mirror `crates/k1-arena/src/arena.rs` (419 lines, 24-byte nodes and separate
hashes). Keep open syntax private. All IDs below are distinct checked u32
indices, scoped to their owning buffer. Range is (start, count) with checked
end. Reject overflow before appending. Never compare IDs across builders.

```text
ExprId, LevelId, MetaId, LevelMetaId, CtxId, EnvId, GoalId, WatchId, SpanId
Node = (tag, loose, operands[4])                   // six u32 words
Store = nodes[], hashes[u64], args[ExprId], levels[], offsets[], levelArgs[LevelId]
        contexts[Ctx], spans[Span], blockers[Key]
Hole = Node(Meta, loose(args), [MetaId, start, count, 0])
Level = (floor:u64, offsets:Range)                 // sorted (Rigid | Flex id, u64)
Ctx = Empty | Extend(CtxId, type:ExprId, name, mode)
Key = Term(MetaId) | Universe(LevelMetaId)
Slot<T> = (solution:Option<T>, watchHead:Option<WatchId>, span:SpanId, name?)
Meta = (creation:CtxId, type:ExprId, slot:Slot<ExprId>)
Solver = terms[Meta], universes[Slot<LevelId>], watches[(GoalId,next:Option<WatchId>)], goals[], ready[GoalId], head, trail[]
Goal = (Equal(ExprId,ExprId) | Instance(hole:ExprId,type:ExprId), CtxId,
        span:SpanId, blockers:Range<Key>, status:Waiting|Ready|Done)
Undo = TermSlot(id,old) | LevelSlot(id,old) | GoalState(id,old)
Mark = (all append-only lengths, head, trail length)
ValueId, SpineId = indices into append-only value and spine tables
Spine = Empty | Snoc(SpineId, Closure)
Closure = (ExprId, EnvId)
Env = Empty | Extend(EnvId, Closure | Local(level:u32))
ZonkState = (epoch:u64, eval[(Closure,mode) -> ValueId],
             quote[(ValueId,depth) -> ExprId], frames[], values[], spines[], envs[])
Value = Lambda(domain:Closure,body:Closure) | Neutral(head,spine) | Data(tag,payload)
```

* Append children first. Traverse Meta arguments as children, including
  under shifts. Creation arguments are stored oldest first, exactly once.
  Extra arguments are binary App nodes. Canonicalize levels by max per atom
  and checked floor as in `crates/k1/src/level.rs`. Narrow rigid parameters
  to K1's u16 on export. Optional hash-consing probes structural hashes,
  checks full payload and child identity, and excludes spans. With interning
  off, distinct IDs still require structural comparison or conversion.
* Start with direct slots. Invert distinct-variable pattern spines, abstract
  extra arguments, follow solutions for occurs and scope checks, and check
  the body against the formal type in its creation telescope before assignment.
  Postpone non-patterns with blockers. Reject unresolved goals at finish.
  Only if measured, union unsolved holes with identical contexts, types and
  identity substitutions. Use rank, trail parent/rank and merge watchers.
  Keep permutations and applied aliases as ordinary solutions.
* Use append-only linked watch cells `(goal,next?)` with a head per slot
  for constant-time registration. On assignment, enqueue each
  still-waiting dependent once. Drain FIFO in its saved context, recompute
  blockers and re-register or mark done. Ignore stale memberships by checking
  current blockers. A contradiction fails the attempt. Trail every mutation
  to old slots and goals. Nested commit keeps undo records for outer marks.
  Rollback restores in reverse, truncates buffers, restores the read cursor
  and removes interner insertions before ID reuse. Never refund fuel.
* Scope memo tables to one immutable prefix and epoch. Advance on assignment,
  union and rollback, discarding all dependent caches before reusing IDs.
  Fail on epoch overflow. Include CtxId in synthesis and comparison keys.
  Keep spans on occurrences and goals so shared nodes retain distinct errors.

## One evaluator, two demands

In WHNF mode evaluate the function of App once, memoize its value, then
apply one suspended argument. A lambda extends its saved environment. A
neutral appends a constant-size linked spine cell. A solved Meta evaluates
its body in the environment formed from its creation arguments, suspended
in the caller's environment. An unsolved Meta stays neutral. Thus the cached
value of `?m a` above is a closure capturing `a`. Following solved aliases
uses the same memoized evaluation frames. No prefix flag or alias compression
walk is needed. Use explicit stacks and charge frames, substitutions, level
expansion, candidate attempts and output against one declaration budget.

Keep transparent unfolding policy in the mode. Force only demanded
scrutinees, following `reduce.rs` (183 lines) for J, pairs, squash, Nat,
nominal recursors and projection of Corec. In export mode substitute holes
and environments, preserving ordinary redexes, with no delta or iota.
Reify binders with fresh local levels, converting back to indices at quote
depth. Share quoted spine prefixes by cell and depth. If a consumer needs
a beta step it requests WHNF explicitly. This permits convertible syntax
changes. Compare checked results and track wire size separately.

Copy reachable closed DAGs through a topological ID map. Reject remaining
flex atoms, holes or escaping locals. Keep the tactic bridge in `term.rs`
(410 lines) on zonked contexts until it accepts IDs. Follow the scratch
discipline of `crates/k1-arena/src/check.rs` (432 lines) and `scratch.rs`
(195), where generated signatures survive by remapping. Use `replay.rs`
(229) for independent v1 checking. Snapshot IDs never enter declaration wire.

## Search and scheduling at mathlib × 100

`instance.rs` (131 lines) indexes the first rigid class argument with
fallback. Preserve local-first reverse order, decrease and depth checks.
For global instances and oriented simp left sides implement
[k1-mathlib-100x §5](k1-mathlib-100x.md) directly. A persistent directory
maps (registry, stable head) to visible module roots. Lazily open that
partition and wildcard roots. Store six-word nodes (kind, payload, arity,
first child, count, list) and four-word postings (slot, priority, ordinal,
flags). Stop preorder discrimination after eight tokens. Wildcards consume
one subtree. Unknown query heads broaden to all compatible branches.
Merge by descending priority, later module and ordinal, then stable symbol.
Deduplicate diamonds by symbol and role. Recheck every candidate under a
mark and replay simp proofs. Record reads including misses for invalidation.

Schedule ready declarations against immutable dependency views, reserving
deterministic slots and committing in dependency order. Cancel dependents
on failure. Bound concurrent scratch by bytes and workers. Never clone the
whole prefix per task. AI drives the supermajority of edits in the target
workflow, so LSP incremental info trees are secondary. Keep declaration
cutoff, stable source spans, bounded error rendering and deterministic
diagnostic order even when discarding all local state.

## Compile matches and recursion to existing eliminators

`nominal.rs` (468 lines) has constructor arms, field/IH names and wildcards,
a Nat index split and restricted direct folds. `term.rs::recursive_call`
checks fixed parameters and a direct child. Extend the frontend in two steps.

1. Build an ordered matrix of patterns, typed scrutinee paths, bindings,
   RHS and span. Bind variables to paths. Specialize a refutable column
   for every constructor, expanding wildcard rows to fresh field wildcards
   in source order. Recurse on fields for nested patterns. First irrefutable
   row wins. Track unused rows and reconstruct an uncovered constructor
   vector for empty reachable matrices. Share identical residual problems
   only under the same telescope and refinements.
2. Generalize indices, target and dependent suffix into the motive. Instantiate
   each minor with its fields and IHs, substitute result indices, then
   reintroduce the refined suffix. For fixed indices use a type-level case
   split (e.g. Unit at zero for vector head at successor) or carry equality
   constraints and transport by J. Close omitted cases only with a checked
   trivial minor or contradiction via constructor discrimination and Empty.
   Failed unification alone proves nothing. Require explicit motives or
   branches when stuck. Supply all mutual motives and minors, then check
   the emitted Rec applications in K1. No UIP or trusted coverage oracle.

For structural calls use the matching IH, quantifying changing accumulators
in the motive. Reject captured parents. For deeper descendants compute
`F x : Σ (r : M x), Below M x` by Rec. Define Below by type elimination
with Unit at leaves and a product of child F **types** at branches, abstracted
over each recursive field telescope. The minor builds this product from
IHs, computes r by projections and returns both. A grandchild uses the
child's second projection then selects its result. Generate mutually per
block on demand. For arbitrary descent define ordinary indexed
`Acc R x` with field `(y : A) → R y x → Acc R y`. Recurse on the supplied
accessibility witness, passing a decrease proof per call. Unfold only on
its constructor. Prove any witness independence needed in the library.

This follows [minimal-core-redesign §5](minimal-core-redesign.md). Its
rough 51k estimate covers a wider lowering family. At this revision
`crates/elab/src/{wf,wf_types,iwf_*,gendefs}.rs` total 14,665 lines.
Use one matrix compiler and reusable combinators, with no anonymous family
encoding, per-function proof suite or new kernel Fix rule.

## Rollout and stop conditions

Targets below are proposed gates, not measurements. Keep a per-declaration
old/new switch until the last gate. Retry from original input with fresh
state only in comparison runs. Never accept a failed check via fallback.

1. Capture baseline and shadow round-trip closed terms. Require identical
   accept/reject, axiom counts and public signatures on `crates/k1-corpus`,
   solver negatives and both checkers with sufficient budgets. Test resource
   failures separately since fuel costs differ.
2. Port builder, trails and queues together. Differential-test rollback,
   sibling contexts, permutation, alias saturation and delayed contradictions.
   Port WHNF and quotation next. Doubling shared prefixes from 10k to 20k
   should cost ≤2.2× frames and bytes for fixed-size arguments in one epoch.
3. Switch search after comparing ordered matches to exhaustive scans.
   Exercise a 10M-entry synthetic dependency graph, wide diamonds and one
   proof edit. Require zero unrelated body reads on warm signature hits.
   Measure five release runs on the same host, cold and warm separately,
   including drop. Target ≥25% lower peak private bytes on shared DAGs
   and ≤5% median elaboration regression on corpus, reporting p99 and RSS.
4. Remove the old path only after parity. Budget ≤750 production lines
   for solving plus reduction versus about 1,140 today, ≤400 additional
   for builder and bridge, ≤800 for matrix and recursion lowering. Count
   helpers across files. Keep the tests. Ship matching separately after
   arena parity so reverting it leaves storage intact.
