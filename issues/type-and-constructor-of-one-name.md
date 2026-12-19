---
title: A constructor spelled like a type takes the type away from modules downstream
status: open
labels: [frontend,elaboration,modules,inductives]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A module can declare a constructor spelled like a type it imports, and use
both: name lookup filters by kind. But a module downstream of it can then
lose the type altogether, depending on what else the first module
declares.

## What was seen

Rattle's x86-64 model ([[rattle-x86-model-adoption]]) names a request
after what it carries: `Req.choice (d : Choice)`, `Req.fence (f : Fence)`.
Copied with the source's names, `lib/x86/machine/request.hthr` had

```
export import x86::machine::memory;        // passes on the type `Choice`
inductive Req { …, Choice(d: Choice), … }  // accepted
```

and checked. `lib/x86/machine/prog.hthr`, which imports it beside another
module that passes on `Choice`, checked too, and used both the type and the
constructor. `lib/x86/sem/interleave.hthr`, which imports only `prog`, was
refused, with and without `--cache`:

```
lib/x86/sem/interleave.hthr:19:25: error[resolve/unbound]: unknown type `Choice`
```

To see it again: move `scripts/lean-import/model-types.json` aside (it is
what makes the importer rename such constructors), print the modules
(`scripts/lean-import/README.md`), and check `lib/x86/sem/interleave.hthr`.

## It depends on the rest of the module

Small files of the same shape pass, whatever the chain of imports:

```
// g0.hthr:  inductive Chz { Aa, Bb }
// gb.hthr:  export import g0;  inductive Rq { Chz(d: Chz), Other }
// gc.hthr:  export import g0;  export import gb;
// gd.hthr:  import gc;  fn probe(d: Chz) → Chz { d }        accepted
```

Reducing the real `request` module by machine (a facade that
`export import`s the type's module and the reduced module, and a client
that names the type) stops at about 45 lines: two unrelated inductives of
nine and four constructors, a function from each into `Type`, and
`inductive Req { Choice(d: Choice), Zz }`. Taking away almost any one
constructor of the two unrelated types makes the client check again.

## Where it comes from

Read from the code; not yet shown by a test.

- A module can hold two entries for one name: the type it passes on
  (origin: the type's module) and its own constructor (origin: itself).
- `Names::origin(module, name)` and `Names::visibility_in`
  (`crates/elab/src/names.rs`) return the first entry for `(module, name)`
  whatever its kind, through `Layered::find`, which searches the newest
  layer first. Which of the two entries that is depends on whether a layer
  was sealed between the import's aliases and the module's own
  declarations, and that is what the rest of the module decides.
- The re-export loop (`crates/elab/src/module_pass.rs`, `'names`) compares
  `origin(previous import, name)` with `origin(this import, name)`. When
  the second answers with the constructor's origin, a type and a
  constructor of one name look like one name from two origins, both
  imports are whole, and the name is passed on from neither
  (the `(true, true)` arm).

So the module itself resolves both by kind, and its importers get neither.

## What is wanted

1. Re-export keeps apart what lookup keeps apart: two imports clash on a
   name only where they give it the same kind from different origins. A
   name that is a type from one and a constructor from another is passed
   on as both.
2. `origin` and `visibility_in` take the kind, or answer with every entry,
   so that no caller's result depends on a layer boundary.
3. When a name is dropped because two imports disagree, "unknown type"
   says so and names the two.

Beyond that, a constructor's name could belong to its type
([[constructor-names-shared-within-module]] asks the same for two
constructors); then `Chz` the type and `Rq::Chz` never meet.

The same pair of names is also resolved differently with and without the
cache ([[same-name-resolved-differently-under-cache]]), which has to be
fixed before the copy can go back to the source's names.

## Until then

The importer spells every constructor of such a type `Type_Ctor`
(`Req_Choice`), for any constructor that would be spelled as a type
anywhere in the model (`scripts/lean-import/model-types.json`), under a
`// workaround: [[type-and-constructor-of-one-name]]` marker.
`lib/x86/README.md` records the rule. It is applied model-wide, whether
or not the type is in scope where the constructor is declared, because a
module downstream of both may come later. Of the 80 types with
constructors in the first 33 modules printed, 26 are renamed for this;
with three whose constructor would hide a standard one (`None`, `Nil`) and
seven under [[constructor-names-shared-within-module]] it is 36, which is
the largest way the copy reads differently from its source.
