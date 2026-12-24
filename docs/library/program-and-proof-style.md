# Definitions, data and proofs: what elegant means here

A style for code that is proved about. A proof inherits how its definitions
and its data are spelled: it cannot be shorter than the statement it proves,
and a statement cannot be shorter than the call it is about. So the order
of repair is the order of this document: definitions, then data, then
proofs. Companion docs: `docs/proof-guide.md` maps Heather's tactics and proof
syntax, and `docs/proof-patterns.md` covers kernel/elaborator cost heuristics;
this one is about what a reader sees.

The standard: a file about a compiler should be about a quarter the size
its first working version is, and easy to read. Nothing in the language
stops that. Where something does, it is a gap to file, not a reason
(`docs/proof-patterns.md`'s rule: a workaround names the issue that would
retire it).

The examples are schematic, an emitter of machine code and the lemmas
about it, so that they stay true as the library changes. Which library
code falls short of a rule, and the work to fix it, is in the issues listed
at the end, not here.

This is a first statement, from Minus's review of the native compiler's
proofs on 2026-11-17. The rules are meant to be refined against the
rewrites they call for.

## 1. Definitions

**Related data goes in a structure, above all when theorems, functions and
helpers would gather around it.** An emitter that takes what it is given
piece by piece, and its lemma that takes the pieces again, are one context
written out twice:

```
fn Prog::emit_copy(self p: Prog, layout: Layout, known: List<Fact>, live: List<Nat>, from, to, len: Nat, labels: Nat) → Compiled
theorem Prog::within_emit_copy(self p: Prog, layout: Layout, known: List<Fact>, live: List<Nat>, from, to, len, labels: Nat): …
```

The values that travel together are a record that every emitter and every
lemma about one would take, and the operands are a value of their own (the
call being compiled). The test for a structure is that second half: several
declarations would be stated over it and helpers would live on it. A result
bundles the same way: what a lemma concludes when it is more than one fact
(the code is in the program, each check held, the run goes through) is a
record with named fields, not a nested conjunction read by counting
`.right`.

**Do not overbundle.** Two values that happen to be passed together once
are two parameters. A record no theorem is stated over and no method lives
on is a tuple with a name.

**A hypothesis does not restate its callee's body.**

```
emitted: (match region.scoped() { False => None, True => region.code(cx) }) = Some(c)
```

is the inside of a function written in a statement because the stage has
no name. Name the stage and state the hypothesis over the call
(`region.emit(cx) = Some(c)`), spell the body with the combinator it is,
and take it apart with `cases`.

**Better where it can be had: make the operation total.** An emitter fails
only where a check fails. One that takes the check's proof returns code,
not an `Option` of it, and there is no `None`/`Some` to invert at any use:
a partial operation takes a found proof, it does not return a junk value or
a maybe to be refuted later.

## 2. Data

**Programs are built, not spelled as nested constructors.**

```
let start = then(r0, Block([MovRI(R9, BitVec::ofNat(capacity))])).clamp(R8, R9, Succ(labels));
let r1 = then(start, Block([SubRR(R9, R8)]));
```

reads inside out. A builder chains in the order the code runs
(`b.set(R9, capacity).clamp(R8, R9).minus(R9, R8)`), and an operation on a
value is a method on it (`p.then(item)`, never `then(p, item)`): the same
rule as methods on the type everywhere else in the library. Whether the
builder is methods, a block form, or a parsed notation is a design
question; that the reader sees instructions in order is not.

**Roles come from a model, not from literals.** Four registers and a
number written in an emitter are one system call's convention written out
at its use. A description of a call (its number, where its arguments go,
where its result comes back) that every call instantiates makes one
emitter and one theorem of several, and makes the theorem say something
general ("for any call placed by this convention"). Scratch registers are
named by role, or handed out, the same way.

**Numbers are written as numbers.** Write `n + 1`, and `n + 4` for
`Succ(Succ(Succ(Succ(n))))`. `Succ` is for a pattern and for where the
constructor is what the proof needs. A count that looks like magic
(`let done = labels + 4`) should not be written at all: a label comes from
the builder, which is also why it is right.

**Lists are written as lists.** `Cons(x, xs)` is the constructor. Write `[x, ..xs]`,
`[x, y]` and `[]`, in terms and in patterns.

## 3. Proofs

**A proof does not restate what it is about.**

```
let whole = p.emit_copy(layout, known, live, from, to, len, labels).prog;
```

is the statement written a third time. With the context a record and the
call a value this is `cx.emit(call).prog`, or not needed.

**Every condition is met by something real.** Minus, 2026-12-24: "We should strongly avoid conditions that are
disconnected from what can actually be proven, because that's how we avoid building wrong things." A theorem whose
conditions nothing meets is proved and says nothing. It happened that day: the theorem on ownership for whole programs asked that a
routine outside of the program does nothing, and every program that prints has one that does something. So a theorem with conditions of its own has a
witness beside it: a program or a value as people would write it, with a proof that it meets all of them
(`lib/native/owning/examples/whole.hthr` is the one for that theorem). Write the witness *first*, with the statement, and the proof afterwards
([[conditions-that-nothing-meets]]).

**A proof that grows huge lacks a piece.** Minus, the same day: it is "usually a sign of needing more compositional pieces that
can abstract over all the random tricky obtuse details". Stop and look for the statement that hides them. It is often a
smaller primitive with a contract, or a view of the same thing in which the details can't be seen.

**A fact that holds by construction is not a lemma.** "An emitter only
appends" proved once per emitter is a family of lemmas with counted
lengths. If an emitter returns the code it adds and sequencing appends, it
is one theorem about all code.

**`calc` chains are the good form**: keep them, and prefer a designated
relation (`<=`) to a `trans` with its endpoints spelled.

**No written motives and no transported matches.** A `match … as λ b => …`
in a proof, or a `j(sym(e), λ o _ => <the function body again>, …)`, is the
elaborator's work written by hand. In the arm of a plain `match`, the goal and every fact that mentions
the value say what they mean for that case. Other forms that replace a motive: `match h:`,
`cases h`, `induct f(…)`, `simp_only(f, h₁, h₂)`, `subst`, `known`. Where
none fits, that is the gap to file.

**A lemma with a dozen parameters is missing a structure**, the same rule
as §1 seen from the proof side. A construction a proof writes out several
times (a bind over a match on an event, say) may deserve its own surface
form.

**Tactics come after this, not instead of it.** A tactic that closes an
ugly goal leaves the ugly statement in the file.

## 4. Names

**What belongs to a type is named in its namespace.** Write
`fn Regex::nullable(r: Regex)`, not `Regex_nullable`. This holds for the
functions on a type, for the laws about it, and for a relation, whose laws go
under the relation: `Eutt::trans`, `StarDiagram::runs`. A family of
definitions about one construction has a namespace too, such as
`Yoneda::eval`. `Type_name` is never the spelling.

**The namespace is the type the definition is about.** Where two areas have
a type of one name, or the short name says too little outside its module, the
namespace takes the full name: the limit of a sequence is `SeqConverges`, and
convergence of a program is `Converges`.

**The last part is short and not taken.** Inside `Regex`, `map` means
`Regex::map` before the list function. So a name must not be

- a keyword: `BoundedOn::constant`, not `BoundedOn::const`;
- a field of the type, or `rec`: `ITree::rec_at`;
- the name of an operation the language looks up, unless it is that
  operation. `let x <- a` calls `Option::bind`, so the dictionary for it is
  `bind_option`.

**Inside its own body a function calls itself by the last part alone**:
`half(k)` in `fn T::half`. The qualified name isn't found there yet
([[qualified-recursive-call]]).

**A constructor is `Type::mk` or `Type { … }`.** Write `SquashOut::mk(x)` or
`SquashOut { out: x }`. An inductive type with one constructor calls it `mk` too,
unless another word says more.

**Use the literal where there is one.** `[a, b]` for a closed list, and
`state with { rip = next }` for a record that differs from another in some
fields. A pair is `(a, b)`. `⟨p, q⟩` builds a proof of `P ∧ Q` or `P ↔ Q`, and
`⟨x, h⟩` one of `∃ x, P(x)`. A bracket in last place is left out: `⟨x, p, q⟩`, not
`⟨x, ⟨p, q⟩⟩`. `⟨…⟩` needs an expected type. Where there is none, write
`And::mk(p, q)`. A record equals its fields put back together, so
`(p.fst, p.snd) == p` is `Refl()` and needs no `match`.

**Transport with `rw`.** `by rw(h)` and `rw(-h); p` say what
`J(|y, _| …, p, h)` says without the motive. For now, keep the `J` in a
library file that has no other tactic
([[unknown-tactic-reported-as-fuel]]).

Definitions that keep an underscore after a capital:

- `U64::MAX_succ`, `I8::HALF_pow` and the like are laws about the constants
  `U64::MAX` and `I8::HALF`.
- `LBL_CHECK` and its neighbours in `lib/c0` are constants, not a type's
  members.
- Files under `lib/x86` marked "Translated from" keep the names of their
  source, so that the two can be compared.

To move a family, use the tool. It resolves every name before and after, and
writes a longer path where the short one would change meaning:

```sh
cargo run --release -p heather-syntax-v2 --example rename -- Regex Step=LoopStep
```

## Where this is tracked

The notation, tactics and names that are still missing are listed in
[the surface plan](surface-plan.md).

The issues hold the library code each rule was read off and what is left
to do; they close as the code is fixed, and this section shrinks with them.

- [[native-emission-context]]: the context record, calls passed whole,
  results as records.
- [[native-emission-total]]: emission that takes its checks' proofs.
- [[native-assembler-builder]]: the builder, `then` as a method, labels
  from the builder.
- [[native-syscall-model]]: call numbers and registers from a description.
- [[emitted-code-claims-without-positions]]: code added, not programs
  extended; claims that compose.
- [[native-run-lemmas-bundled]]: run lemmas with too many parameters,
  written-out matches, the interaction-tree forms.
- [[qualified-recursive-call]]: a function can't call itself by its full name.
- [[k1-anonymous-constructor-literals]]: `(a, b, c)` doesn't work yet.
- [[unknown-tactic-reported-as-fuel]]: a file's first tactic can fail because of
  what was loaded before it.

## 5. What a finished file reads like

Minus on `lib/std/text/regex`, 2026-12-24: "There's various stylistic issues in the regex files", and on names such as `mem_append_r(_, _, _, m)`:
"horrendously ugly, things should be implicit or something". The model is [regex.hthr](../../examples/compiler-sketch/regex.hthr), which checks today:

```heather
Seq(a, b) with (x, y) => Bool::select(Regex::nullable(a), Alt(Seq(x, b), y), Seq(x, b)),   // before
Seq(a, b) => if a.nullable() { Alt(Seq(a.deriv(c), b), b.deriv(c)) } else { Seq(a.deriv(c), b) },   // after

theorem Regex::matches_iff(r: Regex, w: List<Nat>): Iff::<Regex::matches(r, w) == true, Regex::Denotes(r, w)>   // before
theorem Regex::matches_iff(r: Regex, w: List<ℕ>): r.matches(w) ↔ r.Denotes(w)   // after
```

| Instead of | Write | Today |
| --- | --- | --- |
| `Regex::deriv(r, c)`, `map(line, f)`, `filter(lines(text), p)` | `r.deriv(c)`, `line.map(f)`, `text.lines().filter(p)` | works for a type's own functions, also inside of a recursion. `map`, `filter` and the folds have to move into `List`, and `lines` into `Text` |
| `Iff<A, B>`, `iff_refl()`, `iff_trans(h, k)` | `A ↔ B`, `Iff::refl`, `h.trans(k)` | works |
| `f(x) == true`, `Bool::or(a, b)`, `Bool::select(c, a, b)` | `f(x)`, `a \|\| b`, `if c { a } else { b }` | works |
| `Cons(x, xs)`, `Nil` | `[x, ..xs]`, `[]` | works in terms and as patterns, and goals show it like this |
| `with (x, y)` for the results of the recursion | the call itself, `a.nullable()` | works. Where a parameter changes on the way, it stands behind the arrow: `fn Denotes(r: Regex) → List<ℕ> → Type` |

**A function has its `()`, and a proof or a field has none:** `xs.len()`, `text.lines()`, `buttons(3).det()`, but `h.symm` and `p.fst` ([agreed](surface-plan.md), Minus on 24 December: "Proofs are effectively non-data/non-computed"). The first model of the regex files had `a.nullable`, which was wrong.

**What a function is mostly about stands in front:** `orders.solve([17, 19])`, `buttons(3).det()`, and not `solve(orders, [17, 19])` or `det(buttons(3))`. Minus, on the matrices: "just to standardize more strongly on receivers for many cases like that".

**A fact about a relation is one `↔`, and its parameters are implicit.** Not `mem_append_l`, `mem_append_r`, `mem_append` and `mem_append_iff` with three `_` each, but

```heather
theorem Mem::append<A>({ xs, ys: List<A> }, { x: A }): x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys
theorem Mem::filter<A>({ xs: List<A> }, { x: A }, { p: A → Bool }): x ∈ xs.filter(p) ↔ x ∈ xs ∧ p(x)
```

used by `rw`, or as `h.left` for a step that is frequent. A proof that has to write `_` for a parameter shows that it should be implicit.

**A function lives where its type does.** `lines` takes a `Text`, so it is `Text::lines` in the file of `Text`, and not a function of its own in a file for input.

**Much taking apart is a sign.** A `λ` may take a pattern, `λ ⟨u, v, joined, left, right⟩ => …`. But Minus, 2026-12-24: "sometimes that much tearing apart is a sign of weirdness / lack of compositionality / inelegance". So where a proof takes five
parts out of one fact and puts them together again as another, ask first whether a theorem is missing that goes from the one to the other in a step. It is often an `↔` for `rw`. In the regex files, that a word `u ++ v` begins with `c` is such a fact (`List::append_starts`).
Then look once more: what does the fact speak of? There it was any two sets of words, and with a few operations on these ([language.hthr](../../lib/std/data/list/language.hthr)) the case `Seq` of the derivative went from 20 lines to `by rw(deriv_seq, Denotes, Language::after_then, f, g)`.
