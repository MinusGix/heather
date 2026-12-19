---
title: generate decidable_eq needs the user's module to import bool
status: open
labels: [generators,modules,hygiene,diagnostics]
area: language
created: 2026-12-19
updated: 2026-12-19
---

`generate decidable_eq(T);` writes code that names `Reflects`, which the
module using it has to import by hand:

```
import derive;
inductive Vendor { Intel, Amd }
generate decidable_eq(Vendor);
```

```
error[elab/unclassified]: `generate decidable_eq(…)`: the generated `Vendor::same` was
refused: unbound name `Reflects`
```

With `import bool;` added it is accepted. The generator's output is
elaborated in the scope of the module that asks for it, so every name the
generator writes has to be in that scope; nothing in the message says
which import is missing or that the generator, and not the user, wrote
the name.

## What is wanted

A generator's own names resolve where the generator is declared (hygiene
for the names it writes itself), or at least `import derive;` re-exports
what its generators name.

## Until then

The importer adds `import bool;` to a module that derives decidable
equality. Met in the copy of the x86-64 model
([[rattle-x86-model-adoption]]), where most enumerations derive it.
