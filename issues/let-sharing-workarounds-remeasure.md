---
title: Re-measure the shared and extra-function workarounds now that a let is one node
status: open
labels: [elaboration,sharing,performance,native]
area: language
created: 2026-12-01
updated: 2026-12-01
---

[[elaborated-let-sharing-lost]] made a block `let`'s value one node at all
its uses: the finished body goes through `heather_kernel::subst::reshare`,
which puts the value back where each use had a copy of its root. Two
library workarounds were written while that was not so, and neither has
been re-measured since:

- the x86 placement planner (`plan_block`, `plan_from` in
  `lib/native/function_ir/function_ir_lower_structured.hthr`) binds a plan
  read at several places with `shared` (`nat_map.hthr`), because the `let`
  was replanned at each read and that compounded per nesting level
  ([[compile-x86-certificate-memory]]);
- `scan_step` (`lib/lang/lexer/lexer_scan.hthr`) takes its family as an
  argument of a function of its own, because `let f = scan_family(s, b);`
  over a decision tree on `f` ran `scan_family` at each of five comparisons
  and the evaluated lexer probes ran out of fuel.

One node per value is necessary for either to go, not sufficient: what
both reported is *evaluation* per occurrence, and whether the kernel's and
the untrusted evaluator's memos answer a shared node once per scope is
what this issue measures.

## Done when

Each workaround is rewritten as the plain `let` and measured (`scripts/perf
ab --source-patch`, exact counters: eval steps, misses, the probes' fuel):
either the `let` form costs about what the workaround does and the
workaround goes, with `shared` kept only where a `runtime fn` needs it, or
the remaining per-occurrence cost is located (which evaluator, which memo)
and filed against it.
