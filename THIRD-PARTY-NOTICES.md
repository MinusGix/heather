# Third-party material in this repository

Heather is MIT OR Apache-2.0 (`LICENSE-MIT`, `LICENSE-APACHE`). The
directories below hold other people's work, or translations of it, under
their own licences. Each keeps its licence text beside it.

| Directory | What | Licence | In a distributed `heather` binary? |
|---|---|---|---|
| `vendor/cadical/` | The CaDiCaL SAT solver, unmodified sources | MIT, `vendor/cadical/LICENSE` | Yes, compiled in by `crates/sat` |
| `examples/javascript/` and `scripts/ecma-import/` | Excerpts and translations of [ECMA-262, 17th edition](https://github.com/tc39/ecma262/tree/0248456c758431e4bb8e5d26333ff1865123c9cd) | Ecma alternative copyright licence and software licence, [LICENSE-ECMA](examples/javascript/LICENSE-ECMA) | No |
| `lib/x86/` | [Rattle](https://github.com/anthropics/rattle)'s x86-64 model, translated from its AnTT sources. That model builds on Intel XED's data files, on Lean 4's core library and, for the shape of some formulas, on the Cephes library | Apache-2.0, `lib/x86/LICENSE` and `lib/x86/NOTICE` (Anthropic PBC; Intel Corporation; Microsoft Corporation, Lean FRO and contributors; Stephen L. Moshier) | No: nothing embeds these modules today |
| `lib/x86/Tests/Recorded.hthr` | What a processor did with some instructions, from the tests of Sequent's [x86-hol](https://github.com/SequentAI/x86-hol), rewritten in Heather | BSD 3-Clause, at the end of `lib/x86/NOTICE` (Sequent Inc.) | No: nothing embeds this module today |
| `scripts/rattle-import/recordings.py` | The short programs of `tests/x87_probe.c` in Sequent's x86-hol, written again as bytes, to know what their recordings of five processors ran | BSD 3-Clause, at the end of `lib/x86/NOTICE` (Sequent Inc.) | No |
| `vendor/sequent-isa/` | x86-64 and A64 instruction-set models translated from Sequent's HOL4 theories, and from the HOL4 library theories those use | BSD 3-Clause, `vendor/sequent-isa/LICENSE` (Sequent Inc.; Sequent; the HOL4 contributors) | No: nothing embeds these modules today |

A binary release must ship the licence text of every row marked "Yes".
BSD 3-Clause also forbids using the holders' names to endorse or promote
Heather; saying where the models came from is attribution and is fine.
BSD 3-Clause carries no patent grant, so the `vendor/sequent-isa/` files
and `lib/x86/Tests/Recorded.hthr` sit outside the grant a user gets by taking the rest under Apache-2.0.
