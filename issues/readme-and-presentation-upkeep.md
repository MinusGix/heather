---
title: "What a visitor sees first: README, page, showcase"
status: open
labels: [docs,presentation]
area: infrastructure
milestone: [none]
created: 2026-12-08
updated: 2026-12-24
---

A person who hears of Heather opens the README, then perhaps a web page. Both should show in a minute what is special: you
write an ordinary function, prove it right, and get machine code with a theorem.

Today the README leads to a first program and the [first chapter](../book/src/getting-started.md), and a
test runs them. It has no example of its own, and there is no web page.

## To do

- [ ] **One example in the README itself**, about ten lines with a proof that surprises, and the check's output. Keep it under the
  same test as the first chapter.
- [ ] **A strong showcase algorithm.** One that people get wrong, such as binary search or an in-place sort, whose
  full proof is short and readable. A sort in place needs part E of the compiler.
- [ ] **A picture of C, bytes and theorem**: `gcc -O2` code for `memchr`, its bytes, and the theorem that they equal a Heather function, with a
  second one that is refused. With full text for readers who can't see it. It waits for proofs about foreign object files.
- [ ] **A page at `formaliz.ing`** in the style of the logo, with `llms.txt` for agents. The page's source lives outside this
  repository. Interactive worlds are [[web-tutorial-worlds]], the drawn logo is [[procedural-svg-logo]].

Look at the README and at `docs/how-heather-earns-trust.md` again when one of these lands:
- `heather build` stops using C ([[no-c-in-the-build]]) or the first static program has its theorem (part G);
- proofs go to and from Lean, or another kernel checks them;
- the skills for agents ([[agent-skills-pack]]).

Commands: [[cli-frontend-redesign]]. Old examples: [[k1-legacy-examples-and-web]].

The text before the move to K1: `git show legacy-final-2026-12:issues/readme-and-presentation-upkeep.md`.
