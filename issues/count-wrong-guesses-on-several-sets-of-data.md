---
title: Count how often each test is guessed wrong, on several sets of data
status: open
labels: [native, perf, optimizer]
area: heather-in-heather
milestone: [nc-optimizer]
created: 2026-12-25
updated: 2026-12-25
---

Whether a jump or a choice is faster depends on how often the jump is guessed wrong, and the source doesn't say. Without data it is 50 of 100 in a loop that halves what is left, and 10 otherwise (`wrong_guesses` in [choices.hthr](../lib/std/cost/processor/choices.hthr)).
A project can know better. Minus, 25 December: "How much can we measure in representative cases without overfitting to one particular case?" [The design](../docs/native/processor-model-design.md#questions) has the answer in five points, under 307.

*Example.* A project has `lower_bound` and names three sets: random keys, sorted keys, and real ones. For the test `xs[m] < c` the rates are 50, 2 and 31 of 100. A choice pays from 30 on. So the sets disagree, and the report says so, with the worst case of both ways.

## What there is

- **A model of the guesser:** `Guesser` in [clock.rs](../bench/clock/clock.rs). It needs only the places of the jumps and which way each went. It is a little too good at learning: for random tests that come again, the processor takes 1.2 times as long as the model says at 2,048 of them and 1.35 times at 8,192. For 32,768, which nobody learns, they agree.
- **A record of a run:** `trace` in [race.c](../bench/race.c) stops after each instruction. That is slow, about 20 seconds for a million instructions, but it needs no counters, and works in a virtual machine.
- **From which rate on a choice pays:** `usual_processor.pays_from(by_jump, by_choice)`, 30 for a search and 40 for a merge.

## What is missing

1. How a project names its sets. A function that gives a list fits best, `fn random_keys → List<u64>`, since then they are part of the program and the same for everyone.
2. Something that runs a function on them and counts. The program could count by itself: a second version of the machine code, with a counter beside each jump. That is faster than stepping, and the counts of "how often yes" are exact. How often it was guessed wrong still needs the order, so the guesser.
3. A file with the counts that one can read, by function and line, and the compiler that reads it.

## Done when

`heather build --report` says for `lower_bound` with three sets which way it took and why, and with one set less it says the same.
