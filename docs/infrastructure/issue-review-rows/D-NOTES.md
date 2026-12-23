# Group D notes (nothing recorded yet; probes in try-D/, runner tmp-D/t FILE, scaling tmp-D/scale.py NAME k...)
Accepted today (candidates for done): false_elim(by omega) in shapes tested_twice form (fe5, fe6); general-type-universe-mismatch (general_ty, general2, general3);
 value params in result index (valparam_use); mutual member as index type (mutualind2); implicit level polymorphism (levelpoly); partial type args `zip2::<_, Bool>`;
 default mentions type param (defaultty); recursive call with default (defaultrec*), over-application f(xs,3) with a default still refused (overapp2, clear type error);
 aliased scrutinee rec gives right value (alias_rec*); compose(id,id,n), Nil first; Some(hidden)=Some(actual); curried function fields; `have ⟨a,b,c⟩`; n itself in its own arm (param_in_arm);
 match 0 literal (indexzero ok); named args for {implicit} params are checked against their type (namedargs2).
Refused today:
 match h: e; if let h: p = e; hypotheses not refined in arms without `generalizing (h)`; goal hiding the value behind a definition (evmax, matcheq2, neutral_ih);
 code generalizing; T::half recursive; use(x,h) blocked conversion; xs[i][j]; nested number same(same(1)); number pattern: 1000 works now, 2000 and 1000000 don't (depth);
 record update at another index (recupdate); lexicographic, inferred measure ("unknown name gcd2"), decreases on theorem, mutual fns, List<Rose>;
 let above recursive match / match in argument or let: "unknown name", works with `decreases n`; recursion by self-call over indexed family (v1..v9) only `with (ih)` works;
 self-name can resolve to a library function of the same name (v7 `bump`); list-valued/two-index families: impossible arms demanded (listindex, twoindex, treeindex);
 named args for explicit params "unknown named argument"; patterns: words, chars, strings, [a], R|G, guards, P{x,y}; let-else; `have h := e` without type; let {a,b} := ; have (a,b) := ;
 `op as ∙` parses but notation unknown (record, class, theorem); quote/code/Ctx unknown; `partial fn`, `meta fn` parse, then misleading unknown names; x?; := infer;
 decide at ∀ b: Bool; grind on Some(x)=Some(y) fails with "constant pattern binding every parameter"; <- inside a non-tail match arm (bindarm).
Cost: nest 10..80, table, tacmatch, letdup, deepw, exch to 20 all flat. stmtif (nested if in 8 statements) runs out of fuel: likely exponential join points. conjs: omega ignores some conjuncts (k=10: a=3) -> tell group F. Record field count limit between 40 and 79.
Still to run: combin (matched-type exponent), stmtif 4..8, flatif, seqmatch, conjs 2..6, bigrec2 60/64/65; class field override; interface defs; branch equations; class resolution cost.

## Scaling output, second batch
combin 1 544.02ms
combin 2 361.85ms
combin 3 307.74ms
combin 4 468.65ms
combin 5 529.73ms
combin 6 608.51ms
stmtif 4 30.19ms
stmtif 5 495.71ms
stmtif 6 530.31ms
stmtif 7 exit 1 /stmtif7.hthr:9:1: error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps
stmtif 8 exit 1 /stmtif8.hthr:9:1: error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps
flatif 4 328.65ms
flatif 8 304.50ms
flatif 12 exit 1 /flatif12.hthr:13:1: error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps
flatif 16 exit 1 /flatif16.hthr:13:1: error: elaboration exceeded its limit (fuel). Split the declaration into smaller steps
seqmatch 5 151.13ms
seqmatch 10 158.66ms
seqmatch 20 154.31ms
seqmatch 40 141.32ms
conjs 2 154.30ms
conjs 3 154.51ms
conjs 4 168.85ms
conjs 5 139.45ms
conjs 6 exit 1 /conjs6.hthr:2:85: error: omega: counterexample to 5 <= a [a = 3]
bigrec2 60 188.78ms
bigrec2 64 143.55ms
bigrec2 65 exit 1 /bigrec265.hthr:2:1: error: duplicate or excessive fields

[exited with code 0]
