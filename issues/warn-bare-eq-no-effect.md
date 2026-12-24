---
title: "Warn on a bare `a = b;` statement with no effect (likely meant `:=`)"
status: closed
labels: [frontend,diagnostics]
area: language
created: 2026-07-24
updated: 2026-12-24
---

Deferred to when the frontend has a warning mechanism (none yet). Once statement blocks and an effect/assignment form exist ([[goal-holes]] brings block statements; [[effects-direction]] fixes the assignment glyph as `:=`/`<-`), a statement-position `a = b;` is suspicious: `a = b` is a *proposition* (a type), so as a bare statement it computes nothing and discards a value — the author most likely meant the assignment `a := b;`. Emit a warning suggesting `:=`.

Follows the equality-notation decision ([[surface-syntax]], 2026-07-24): merging `=` for binding + equality makes `==` a rejected token, and makes this the one residual foot-gun. Purely a diagnostic — no soundness stake (the kernel gates everything). Blocked in practice on a warnings channel + the statement/effect surface; file now so it is not forgotten.

## Log

- 2026-08-16: ONE OF THE TWO BLOCKERS IS GONE (2026-08-16): the warning channel exists (docs/elaborator/diagnostic-warnings-design.md), landed with [[match-arm-redundancy-warning]] as its customer. `Elaborator::warn(msg, span)` raises one, `take_warnings()` drains it, the CLI renders it like an error with the severity word changed, and a warned file still checks and still exits 0 — which is precisely the "purely a diagnostic, no soundness stake" shape this issue asked for. Nothing here was implemented: this issue stays open on its OTHER blocker, which is untouched and is the substantive one — there is no assignment form, so `a := b;` is not a spelling anybody can be advised to write ([[effects-direction]] fixes the glyph). Warning about a bare `a = b;` before the alternative exists would be advice that does not parse, which the diagnostics round just spent a correction learning is worse than saying nothing.

When the assignment form lands, what this issue needs is one `self.warn` at the statement loop's expression-statement case and a test — the channel's §8 records this issue by name as its known next customer.
- 2026-10-28: Pointer update (tracker tidy): [[effects-direction]] is closed as decided, and the assignment form this issue waits on now belongs to [[effects-uniqueness-surface]], which builds the surface with `:=` as its glyph.
- 2026-10-31: 2026-10-31: docs/language/sequencing-surface-design.md §4/§10: an expression statement in a pure scope is refused ("a statement here discards a pure value"), and a statement `x = e;` gets the hint "to assign, write `x := e`" on that refusal. So this lands with R3a ([[pure-imperative-statements]]) as a hint on a refusal, not as a separate warning.
- 2026-12-24: Closed: merged into [[messages-that-dont-say-what-is-wrong]]. It has a row there.
