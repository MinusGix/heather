# Third-party material in this repository

Heather is MIT OR Apache-2.0 (`LICENSE-MIT`, `LICENSE-APACHE`). The
directories below hold other people's work, or translations of it, under
their own licences. Each keeps its licence text beside it.

| Directory | What | Licence | In a distributed `heather` binary? |
|---|---|---|---|
| `vendor/cadical/` | The CaDiCaL SAT solver, unmodified sources | MIT, `vendor/cadical/LICENSE` | Yes, compiled in by `crates/sat` |
| `vendor/sequent-isa/` | x86-64 and A64 instruction-set models translated from Sequent's HOL4 theories, and from the HOL4 library theories those use | BSD 3-Clause, `vendor/sequent-isa/LICENSE` (Sequent Inc.; Sequent; the HOL4 contributors) | No: nothing embeds these modules today |

A binary release must ship the licence text of every row marked "Yes".
BSD 3-Clause also forbids using the holders' names to endorse or promote
Heather; saying where the models came from is attribution and is fine.
BSD 3-Clause carries no patent grant, so the `vendor/sequent-isa/` files
sit outside the grant a user gets by taking the rest under Apache-2.0.
