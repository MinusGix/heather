# Live Tac programs

Load the tactic corpus support and reflect_kit, then load
`live::REQUESTS_V2` in place of the closed requests module. Register a
`TacRunner` with `Procedure::Program("my_program")`. The named definition
must be a closed `Tac<Expr>` or `Tac<Bool>`. The original candidate search
also works with the smaller corpus signature.

For example, a program can test whether the first argument proves the
current target and return its checked assignment.

```text
fn my_program -> Tac<Bool> {
    Ask<Bool>(Assign(Hd(1)), |ok: Bool| Pure(ok))
}
```

Handle 0 denotes the original goal. Handles 1 through n denote the input
arguments in order. Snapshot returns a postorder DAG of the focused target,
local types and extra roots. Node indices belong to the snapshot. Each
node carries an invocation-local handle. Equal subterms in the same scope
share IDs. Depth and node budget overflow abort the request. The native
TacHost snapshot API retains its explicit Cut markers.

View recognizes global applications and Pi binders. Spine preserves all
arguments. OpenBinder returns a local token, its domain handle and a body
handle. Use the token in LamExpr or PiExpr to scope references to the local.
Global takes an absolute prefix ID with zero universe instantiations.
Hd can retain other instantiations from checked input. App supports an
explicit Blank for a type parameter immediately before its value argument.
Unresolved blanks fail. Equation infers the carrier from the left endpoint.
The kernel checks every final submission against the original telescope
and goal. The producer cannot add declarations. The module also rejects
direct and transitive references to assumptions in submitted proofs,
including through opaque theorem bodies.

Open creates a typed subgoal in the original telescope. Focus selects it
and returns the target handle. Assign checks the focused target and writes
once. Solution returns a quote for reuse. Mark and Restore cover focus,
goals, assignments, handles and candidate selection. Restore consumes the
mark and newer marks. It never refunds fuel or recycles discarded IDs.
All open subgoals must be solved before Pure. A Bool success requires a
root assignment or a checked candidate.

For V2 `Procedure::Program`, `Constructors` takes a nominal type handle.
Each constructor handle has its family parameters applied. An independent
field carries a type handle. A field referring to earlier fields has
`None` because it cannot be quoted in the ambient context. Enumeration
does not solve index constraints.

`MatchConclusion` matches a rule type handle against a target handle.
It recognizes first-order applications, Id, successors and variables.
`CompleteSlots` checks the supplied proof against its type, instantiates
each argument and searches the ambient telescope for missing premises.
It returns a handle only after checking the full application. Search
is bounded by 32 slots and the invocation step budget. OpenBinder tokens
are scoped to quotation and cannot be used as ambient handles. Use
`Procedure::Search` for the original candidate-index convention.

## Solvers

- Cdcl accepts clauses, variable count and search fuel. For refutation,
  also pass a valuation. The adapter runs cd_search and checks cd_steps
  through the LRAT checker before applying cd_refuted. The model branch
  checks all_true under cd_valuation.
- CutSat accepts a database and certificate for check_proof. For a
  diagnosis, pass the five cs_diagnose_sat inputs and a Boolean predicate
  on the resulting message and notes. Loading `live::CUTSAT_CONSTANT_EQ`
  after cutsat_cert also enables the single integer argument form. It
  proves disequality with zero using the constant equality clash checker.

- For arithmetic consequences, implement the optional
  `Host::cutsat_certificate` hook in a host that owns the omega laws.
  Return `Some` with the closed definition from
  `heather_k1_omega::cutsat(laws, env, ctx, cuts, goal, fuel)`, mapping errors to
  K1 errors. Return `None` to use the existing checker and diagnostic
  forms. Each `Cut::Derive` states a proposed linear consequence in the
  original context. `Cut::DivMod` supplies a positive constant divisor,
  dividend, quotient and remainder. Omega proves both the equation and
  the strict remainder bound. TacRunner checks the declaration, specializes
  it to the local variables and checks the goal before quotation. The
  host remains responsible for rejecting transitive axiom dependencies.
  This interface does not automatically decode the corpus CProof tree.
- `Procedure::Ring` dispatches literal `rSame` applications to
  `Simp::rat_ring`. It expects the ring fixture's Nat laws and the globals
  named by `RatIds`. A module with different names can supply `NatLemmas`
  and `RatIds` directly. Each side must be a Rat::mk with an OfNat numerator
  on both sides or a NegSucc numerator on both sides. Denominators are
  successors of the stored indices. The final check uses the original
  target. Arbitrary signed numerator variables need additional Int laws.

See `../elab-v2-arena/tests/live.rs` for complete imports, registrations,
hostile programs and wire replay. The tests flatten each import chain.
Remaining work includes automatic module registration, full legacy reply
types, higher-universe and implicit argument inference, and translation
of branching corpus CutSat proofs to checked arithmetic sequents.
The V2 interpreter fails closed on unsupported requests. The 64 host
request limit includes intermediate checked reductions.

## Release measurements

Run from the repository root.

```sh
scripts/test --release -p heather-elab-v2-arena --test live latency -- --ignored --nocapture
```

Each of 30 fresh modules receives a first theorem and then a second
theorem with the same goal and a new name. One extra warm-up pair is
replayed independently. Times cover extend_with through checked
publication, excluding parsing, setup and wire replay. The base benchmark
at 63434460a timed only the first theorem. Units are nanoseconds,
median / nearest-rank p95.

| Workload | Base | V2 first call | V2 reused prefix |
|---|---:|---:|---:|
| bool_taut | 20161556 / 24608265 | 18000939 / 52569997 | 12134079 / 14196591 |
| LRAT | 7397949 / 9349227 | 7416745 / 10746397 | 1513159 / 2068853 |
| ring | 2562867 / 3623200 | 1759760 / 2176271 | 1496670 / 1949656 |
| backtracking | 6986089 / 9535737 | 7067216 / 11104296 | 440317 / 646808 |
| CDCL opposing units | unavailable | 19937437 / 23381729 | 4756125 / 5707318 |
| CutSat weighted clash | unavailable | 26019314 / 28599893 | 1728556 / 2437559 |

The checked replica belongs to one append-only module. It replays only
newly committed globals. Provisional arithmetic uses a disposable replica.
Query checkpoints and rewind are constant in prefix size. Rewind also
removes probes per new interned node or level. The benchmark caches
neither goal results nor proof terms between calls. Boolean and ring
remain below the 3x target. Profiling proof construction, conversion and
publication separately is the next useful measurement.
