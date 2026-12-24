---
title: Running the compiler opens the whole proof about it
status: open
labels: [k1,native,performance]
area: heather-in-heather
created: 2026-12-24
updated: 2026-12-24
---

`heather run main::sum 10,20,12` takes 1.8 seconds when everything is in the cache:

| | seconds |
| --- | --- |
| find and read the files | 0.1 |
| open 640 modules, of which about 540 are the proof that the compiler is right | 0.65 |
| prepare to elaborate against them | 0.1 |
| read the function, and work out its bytes and those of the file | 0.35 |
| check the proof: load what it mentions (0.41), check it (0.13) | 0.55 |

Opening the proof about the compiler is of use only to the last step, which takes the final theorem and looks at no proof.
The last step is [[proof-loads-what-it-mentions]].

These modules come in through the imports. `Native::outcome` (`lib/native/object/outcome.hthr`) needs `compile_native`, which needs
`machine::select`, `machine::plan` and `machine::routine`. These hold the compiler's functions and the theorems about them in the
same files, so they import what the theorems are about:

| A file that imports only | opens | and took |
| --- | --- | --- |
| `native::native` (the language and the reader) | 57 modules | 0.12 s |
| `native::object::write` | 51 | 0.12 s |
| `native::machine::divide` | 470 | 1.1 s |
| `native::machine::select` | 528 | 1.3 s |
| `native::machine::compiled` | 596 | 1.6 s |

**What is needed:** the functions of the compiler in files of their own, which import the syntax of the instructions and not what a processor
does with them, and the theorems beside them. For example `machine/select.hthr` with `fn select…`, and `machine/selected.hthr` with
what is proved about it, which is there already for a part. The encoder would have to be apart from the claims about it in the same way.

Then the first use of the compiler in a new project would also not have to wait for the check of the whole proof (41 seconds on four cores),
if someone only wants to try a function.

[[many-imports-rescope-names]] is the other half: what one opened module costs. The times in the table above are from before 2026-12-24, when that became three times less.
