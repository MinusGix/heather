---
title: A name declared in two modules is resolved differently with and without the cache
status: open
labels: [elaboration,modules,cache,bug]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A name declared in two modules is resolved one way by a plain `check` and
another way under `--cache`. Two cases, both small; in each the verdict of
the same sources depends on the flag.

## 1. A type and a constructor of one name: refused only under `--cache`

```
// ta.hthr
inductive Chz { Aa, Bb }
// tb.hthr
export import ta;
inductive Rq { Chz(d: Chz), Other }
fn inside(d: Chz) → Rq { Chz(d) }
// td.hthr
export import tb;
fn viaTd(d: Chz) → Rq { Chz(d) }
// te.hthr
import td;
fn probe(d: Chz) → Chz { d }
```

```
$ heather check td.hthr
td.hthr: ok
$ heather check --cache td.hthr
td.hthr:2:13: error[elab/unclassified]: `Chz` cannot be used here
$ heather check te.hthr
te.hthr: ok
$ heather check --cache te.hthr
td.hthr:1:1: error[elab/unclassified]: module `td` could not be placed in its world:
replaying `tb`: stored module metadata conflicts with the accepted name registry
```

"cannot be used here" is `name_miss` finding the constructor after the
kind-filtered type lookup found nothing, so under the cache the type's
entry for `Chz` is not in the registry when `td` is elaborated. The
second message says the stored image of `tb` and the registry disagree
about the same name.

## 2. Two constructors of one name, one local: refused only without `--cache`

```
// na.hthr
inductive Klass { Benign, Fault }
// nb.hthr
import option;
export import na;
inductive Exc { Fault, Other(n: Nat) }
fn raise(k: Klass) → Option<Exc> {
    match k {
        Benign => None,
        Klass::Fault => Some(Fault),
    }
}
```

```
$ heather check --cache nb.hthr
nb.hthr: ok (cache)
$ heather check nb.hthr
nb.hthr:9:30: error[elab/unclassified]: `Fault` is a constructor of `Klass`,
which is not the expected type here
```

The module's own `Fault` should hide the import's
(`resolve_bare_kinds` keeps `local_origin` ahead of imported hits), and
under the cache it does.

## Why it matters

A verdict that depends on `--cache` means one of the two is wrong, and the
fast lanes (`scripts/test --fast`, `--pr`, `-P inner`) all run under the
cache. Both cases were met copying the x86-64 model
([[rattle-x86-model-adoption]]), where a constructor is often named after
the type it carries ([[type-and-constructor-of-one-name]]) and a narrower
type often reuses a wider one's constructor names
([[constructor-names-shared-within-module]]).

## What is wanted

The two paths agree, with a test for each case in
`crates/cli/tests/unified_demand_cache.rs` (two-file sources, a cold and a
warm run, and the plain run as the reference). The root cause of neither
is known yet. For case 1 the demand index (`crates/elab/src/demand_index.rs`,
`exported: BTreeMap<String, SymbolEntry>`) holds one entry for each name,
so a name that is a type from one module and a constructor from another
can have only one of them demanded; that is the first place to look.

## Until then

The importer writes a constructor whose name two types in scope share as
`Type::Ctor` (marker
`// workaround: [[same-name-resolved-differently-under-cache]]`), and
[[type-and-constructor-of-one-name]] keeps case 1 from arising. Every
generated module is checked both with and without `--cache`.
