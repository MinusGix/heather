# `scripts/lean-import`: Heather from Lean's own reading of a Lean module

The x86-64 model copied into `lib/x86` is 414 Lean files. Copying them by
hand loses accuracy in small ways, and no reader would find the losses.
This directory prints the Heather from what Lean itself understood of each
file, by fixed rules, so that the copy says what the source says and any
place it does not is a rule one can read.

`lib/x86/README.md` is the reader's side: how each Lean form is written in
Heather (§2 there), what stands for each function of Lean's core library
(§3), and the departures (§4). This file is the importer's side: how to run
it, what it keeps between runs, and how to change it.

## How it works

1. **`Dump.lean`** runs inside Lean on one module of the model. For each
   command of the file it writes the syntax tree, and beside it what the
   elaborator found: for every term the constant it resolved to, its type
   and the type expected of it, and the signature of every constant named.
   For a function defined by structural recursion it records the argument
   Lean recurses on (`recArg`). Where the source leaves Lean to find a
   term, it records the term Lean found (`exX`): a `_`, a constructor whose
   fields are implicit, and a call whose type parameters only the expected
   type fixes, through an alias its result is written with. For each
   action a `do` block lifts out of a term (`(← e)`), which Lean binds to a
   hygienic `__do_lift` variable, it records the variable and the span of
   the action (`lift`), so that a term Lean found that names the variable
   can be printed with the action bound by name.
   The result is one JSON file for each module.
2. **`model_types.py`** reads all the dumps and writes
   `model-types.json`, the names of the model's types. A constructor that
   would be spelled as one of them is renamed where its type is declared
   (`issues/type-and-constructor-of-one-name.md`), and that has to be known
   before the first module is printed. Beside it, `model-type-paths.json`
   lists every type by its full Lean name, for the path rule: a
   definition's owner is the longest part of its name that is a type
   (`issues/path-owner-must-be-a-type.md`).
3. **`translate.py`** prints one Heather module from one dump. It does not
   parse Lean and does not guess what a name means: which function a dotted
   name is, which arguments are implicit, what type a `fun` has, all come
   from the dump.
4. **`check.sh`** has Heather's kernel check what was printed.

A form with no rule is not approximated. The declaration is printed as a
`// TODO(lean-import): …` comment holding the Lean source, and counted in
the report on stderr; a module is done when that count is zero. A theorem
is printed as a `// THEOREM(lean-import)` comment holding its statement,
since its proof has to be made afresh in Heather.

## Running it

Lean 4.33.1 (the toolchain upstream pins; `lake` on `PATH`), in a checkout
of upstream at the commit `lib/x86/README.md` names, built once:

```bash
cd <rattle>/x86-model/x86/lean && lake build X86
```

Dump the modules (paths under `X86/`, without `.lean`), then the type
names:

```bash
scripts/lean-import/dump.sh <rattle>/x86-model/x86/lean <json dir> State/Cet State/Debug
```

```bash
python3 scripts/lean-import/model_types.py <json dir>
```

Print them into `lib/`, in the order they import each other, and check:

```bash
scripts/lean-import/run.sh <rattle>/x86-model/x86/lean <json dir> lib State/Cet State/Debug
```

```bash
scripts/lean-import/check.sh lib state/cet state/debug
```

`check.sh` checks under `--cache`. A name can be resolved differently with
and without it (`issues/same-name-resolved-differently-under-cache.md`), so
a batch is also checked once without:

```bash
target/release/heather check --limits dev,cpu=900 lib/x86.hthr
```

A new module is then added to `lib/x86.hthr`, and `scripts/fmt --check
lib/x86` and `heather check --cache --review` are run on it; the printer's
output is already in the formatter's form.

## Comparing results with the Lean

The kernel's check shows that what was printed is well typed, not that it
computes what the source computes. For that the generators under
`lib/x86/evidence/lean/` evaluate the Lean definitions on chosen inputs and
print the results as Heather theorems about the copy
(`lib/x86/README.md` §5). A generator for printed modules does not restate
the copy's names. It prints the Lean name, `⟦c:X86.Quirk.amdApic⟧` for a
constructor and `⟦d:X86.Feature.sse3⟧` for a definition, and
**`vectors.py`** writes the spelling this importer gave it, from
`names.json` and the same path rule `translate.py` uses. A constructor is
written `Type::Ctor`, so the test module need not know which types share a
name, unless its name already carries its type's (`FloatException_Invalid`);
a constructor with no name recorded is an error.

**`vectors.sh`** runs a generator, the name pass and `scripts/fmt`:

```bash
scripts/lean-import/vectors.sh <rattle>/x86-model/x86/lean lib/x86/evidence/lean/ConfigStateVectors.lean lib/_tests/x86/x86_state_tests.hthr state
```

A theorem Heather's kernel cannot decide yet (it runs out of fuel, or
the gap is a filed issue) is listed with that issue in
`lib/x86/evidence/blocked/<test module>.tsv`, one `<theorem>\t<issue>` a
line, and `vectors.py` prints it as `// blocked by [[issue]]: theorem …`:
the result Lean computed stays in the file, unchecked, until the issue is
closed and the line is taken off. A listed theorem the generator no longer
prints is an error, so the list cannot go stale unseen.

**`ModuleVectors.lean`** is the generator for any module: given Lean
module names, it asks every definition in them at sampled arguments
(`lib/x86/README.md` §5 says which) and prints the value Lean reduces each
call to, and on stderr the definitions it left out, with the reason. Its
header in the printed module lists the modules, which is what to give it
again.

`ConfigStateVectors.lean` has three small pieces of Lean metaprogramming
that later generators can copy: `ctors% T` (the constructors of `T` that
take no arguments, so a table is asked at every entry), `constsOf% T`
(every definition `T.x : T`, so every feature is compared, not a chosen
few), and `derive_h T` (a value of `T` as the Heather expression for it,
constructor by constructor, so a function can be asked at values with
arguments and its result compared as a value).

A batch is not done when it checks. It is done when its results are
compared, or the README says which are not.

## What is kept between runs

| File | What it holds | Written by |
|---|---|---|
| `names.json` | The Heather name of every constructor printed so far; `type:` the name of a type that had to be renamed (`Sem.Env` is `Sem_Env`); `large:` the aliases that are one universe up because they mention `Prop`; `module:` the Lean module that declares each type | `translate.py`, a module at a time, in order |
| `model-types.json` | The names of the model's types | `model_types.py` |
| `model-type-paths.json` | Every type of the model by its full Lean name | `model_types.py` |
| `overrides/<Lean module>.hthr` | Declarations written by hand for that module: `//@ replace <Lean name>` … `//@ end`, `//@ omit <Lean name>`, and `//@ header` … `//@ end` for lines of its header | by hand; none so far |

`names.json` is why modules are printed in import order: a module's
constructors are named when it is printed, and later modules look the names
up. Printing one module again is safe once those it imports are in the
file.

## The rules, by where they live

`translate.py` is one class. A term's rule is the method named for its
syntax kind (`t_Term_app`, `t_Term_match`, `t_Term_do`); a command's is
`d_…`. Each rule that answers to something Heather lacks adds the issue's
name to the module's header as a `// workaround: [[issue]]` marker, so that
the spelling can be turned back by script when the gap closes.

| Lean | Rule | Where |
|---|---|---|
| a constructor | its name with a capital; `Type_Ctor` for every constructor of a type one of whose names a type of the model, a standard type, or an earlier constructor of the module has; `Type::Ctor` at a use where two types in scope share the name | `assign_ctor_names`, `sharers`, `ctor_name` |
| a type under another that has functions of its own (`Sem.Breakpoint`) | `Owner_Name`, at the top level: a type under an owner can have no members | `assign_ctor_names` |
| a core function (`List.map`, `BitVec.toNat`) | the table `CORE`: a member called with a dot, a path, or a template | `core_call` |
| a model function `X86.A.f x` | `x.f()` where Heather can call it with a dot, else `A::f(x)` | `model_call` |
| named arguments | put in their parameters' places | `place_named` |
| `structure`, `{ s with … }` | `record`, `s with { … }` (a nested field as a nested update) | `with_update` |
| several fields under one field in one update (`{ s with debug.dr6 := a, debug.dr7 := b }`) | one nested update of that field | `with_update` |
| a structure's parent part written whole (`toPhysFrame := frame`) | the parent's fields, each read from the value, bound first unless it is a name | `parent_parts` |
| a method of a parent structure called with a dot (`t.present` with `present` on `SystemSegment`) | the call on the part read back, `t.SystemSegment().present()` | `emit_call`, `parent_path` |
| `inductive` with indices | indices as parameters, an equation for each in every constructor | `relation` |
| `[DecidableEq π]` on a type | the equality test as the type's first value parameter | `unbound` |
| `match` on several values, whole-value names, or-patterns | a pair; `_` and a `let`; a row for each alternative | `match_build`, `match_rows` |
| a deep pattern in a recursive function, or across several values in a dependent or recursive `match` | one `match` a column at a time, constructors in the order the rows name them; a row that names the whole value rebuilds it with `let` only where the recursion descends through it | `matrix_match`, `ctor_split`, `rest_arms` |
| a pattern variable that rebinds a parameter's name in a recursive function | the name with a number (`left2`) | `rename_shadowing` |
| `_` as an argument | the term Lean found | `t_Term_hole` |
| a call whose type parameters come from the expected type through an alias result | the type arguments written (`ex86Memory<P>(p)`) | `model_call`, `unfixed_generics` |
| a call bound by `←` whose implicit arguments only a later use fixes | the arguments Lean found, read off the call's type where it stands: a type in angle brackets, a value by name (`rmReg(sz := sz)`); an argument that names another lifted action has that action bound by name first | `found_from_type`, `loose_generics`, `unfixed_values`, `lifts_named`, `hoist` |
| `f a b` where `f`'s result is a function under an alias | one call, `f(a, b)` | `emit_call` (`head_docs`) |
| `let x := [a, b]` | the type Lean found written, `let x: List<T> = …` | `let_stmt` (`listlit`) |
| `xs[i]?` on a list | `xs.nth(i)` | `t_index_opt` |
| `Empty` | `False`, with `import logic;` | `CORE_TYPES` |
| the source's leading comment lines (its copyright and licence notices) | the same lines, as `//` comments, at the head of the file | `translate` |
| a name under `X86.Insn` | without `Insn`: the namespace is not written | `OPEN_NAMESPACES`, `root_len` |
| `Lts.Steps`, `Lts.Trace` | the hand-written functions of `lib/x86/base/lts.hthr`, without type arguments | `NAME_OVERRIDES`, `HAND_FUNCTIONS` |
| `do`, `←`, `return`, `if`/`match` in `do` | a block with `let x <- e;`, `(<- e)`, `Pointed::ret(…)` | `do_seq`, `do_element`, `hoist` |
| a `do` block that is an argument | a block of its own, with `M := <carrier>` on its `Pointed::ret` | `t_Term_do`, `carrier_arg` |
| `instance : Monad M` | `instance Bind<M>` and `instance Pointed<M>` | `d_instance` |
| `variable`, `section`, `namespace` | binders added to the declarations that use them | `variable_binders` |
| `def f : A → B \| p => e` | a function of the arguments matched | `equations` |
| a `match` on an indexed family's value where another argument's type names the index (`writeReg (r : Reg sz) (v : Bits sz.bits)`) | the convoy: those arguments are λs of the match's value, `let go: … = match …; go(v)` | `equations` |
| a name Lean made hygienic (`x._@…`) | its own name; `_` in a pattern that never reads it; in a `_` arm whose one such name is the whole value, the scrutinee's name | `hygienic_holes`, `hole_pat`, `ctor_pat` |
| a local named `split`, `match`, `fun`, `if` or `Type` | `splits`, `matched`, `func`, `iff`, `ty` | `KEYWORD_LOCALS` |
| `f <\| x`, `x \|> f` | the call `f(x)` | `t_pipe_left`, `t_pipe_right` |
| `fun x => e` where the call leaves `x`'s type open (an implicit only the result names) | `λ (x: T) => e`, the type Lean found | `unpinned_domains`, `t_Term_fun` |
| `let x ← if …` or an `if` argument whose branches are all `pure` or list literals | the binder's type written, `let x: T <- if …`; an argument ascribed, `(if …: T)` | `unanchored`, `let_stmt`, `ascribed` |
| `deriving DecidableEq` | `generate decidable_eq(T);` | `deriving` |
| an alias of a type that mentions `Prop` | `→ Type<1>` | `large` |

## Changing it

- **A form has no rule.** The report names it and the declaration. Add
  the rule where the table says its kind lives, print the module again,
  and check. `python3 scripts/lean-import/translate.py <dump> <source>`
  alone prints to stdout.
- **A result differs from the Lean.** Read the printed function against
  its source first. If the text is the source's, the fault is below the
  printer: the first such case was Heather's own `match`
  (`issues/shared-arm-body-shadowed-by-inner-level.md`). Reduce it to a
  function of a few lines outside the model, file it, and fix it there.
- **A rule prints something Heather refuses.** The check is the test of
  every rule: a rule is right when what it prints checks and reads as its
  source. Three rules were wrong in ways found only because the check
  refused their output (a named argument put in the wrong place; a nested
  `do` whose actions ran in the block outside it; a self-reference printed
  as a pattern variable), so no batch is taken on reading alone.
- **Heather cannot say it.** File the gap (`scripts/issue new`), print the
  nearest thing under a marker, and record the departure in
  `lib/x86/README.md` §4 if the module then says something its source does
  not.
- **One declaration needs a hand.** Write it in
  `overrides/<Lean module>.hthr`, where it replaces what the printer would
  print, and say why in `lib/x86/README.md` §4.
