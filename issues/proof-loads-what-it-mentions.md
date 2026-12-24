---
title: A short proof loads everything that its theorems mention
status: open
labels: [performance,kernel,elaborator,modules]
area: language
created: 2026-12-24
updated: 2026-12-24
---

A small proof by a large theorem spends its time on loading. The last step of `heather run main::sum 10,20,12` applies
`Elf::exported` to 94 bytes of code. That module has eight declarations and takes 0.55 seconds with everything in the cache
(`heather check --profile` of what `heather build --proof` writes):

| | seconds |
| --- | --- |
| decode what the imports say and how they unfold ("load imports") | 0.20 |
| give 7,341 imported declarations to the kernel ("kernel imports"), 20 µs each | 0.14 |
| copy the module three times, for the tactic `read` ("copy for tactics") | 0.07 |
| the kernel's check of the eight declarations | 0.10 |

It loads 7,341 declarations since a definition brings everything that its body mentions, and so on (`Loaded::close` in
`crates/k1-modules/src/lazy.rs`). The theorem says what a processor does, so that is most of the model of x86, and `compile_native` brings the whole compiler.
The check unfolds few of them.

**What would help:** the kernel and the elaborator know an import by its type at first, and ask for its body when they unfold it for the
first time. Then a body that nobody unfolds brings nothing. The declarations that types mention would still have to be there.

This isn't only about native code. Any file that applies one theorem of a large library pays for it, and it grows with what the
library's definitions mention, not with the file.

Since 2026-12-24 the questions of `heather run` share what they load ([[compiler-questions-load-the-rules-again]]). The fourth and the fifth need 7,500 declarations more than those before, nearly all of them
the model of x86, which `Elf::Runs` mentions. That is 0.45 of the 1.7 seconds. All modules are still opened before the first question, 0.5 seconds, also those that only have proofs.

The first question asks for 930 declarations, and a wrong argument is refused after it. It was several thousand as long as the words of an import line counted as names: `import native::executable::runs;` loaded each
declaration called `runs`. One of them came to be a constructor of `Talks`, and brought the model of x86 along.

**It needs the kernel.** An import that is there with its type and without its body was tried from outside, for the definitions of x86. The module is refused, since the types of other imports are only
right when these definitions unfold: `bits(w)` in the type of a theorem has to compute. Nobody can say beforehand which ones. So the kernel would have to say which body it asks for, get it, and go on.

**Where the time of a whole run goes** (`heather run hello.hthr --profile`, 824 modules, all in the cache, with another job on the machine, so only the shares mean something): finding the files 8%, reading and parsing all of them 9%, opening them 37%, and the three questions with the proof 46%.
Half of the last part is loading, as above. The first three are the same for each program, and most of these modules are proofs that the compiler is right. They are parsed and planned since `open_files` needs the names of everything that can be asked about.
A module whose receipt fits could be opened only when a name leads to it. That is a change in `crates/k1-modules`, for whoever has the loader.

[[declarations-restart-for-imports]] is about imports that are asked for too late, and [[many-imports-rescope-names]] about opening the modules.
