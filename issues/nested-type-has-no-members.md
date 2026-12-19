---
title: A type declared under an owner's name can have no members
status: open
labels: [frontend,records,ergonomics]
area: language
created: 2026-12-19
updated: 2026-12-19
---

A record declared under an owner's name (`record Sem::Breakpoint`) can have
no members: a member is attached to exactly one type, so
`fn Sem::Breakpoint::covers(self b: Sem::Breakpoint, …)` is refused ("has
more than one qualifier"). The importer therefore declares such a type at
the top level with the owner in its name, `Sem_Breakpoint`, whenever the
model gives it functions of its own (`scripts/lean-import`,
`assign_ctor_names`), as it already did for a type whose owner is declared
after it ([[type-under-owner-declared-later]]).

Met in the x86-64 model's `Sem/Breakpoint` (`Sem.Breakpoint`,
`Sem.AccessLog`) ([[rattle-x86-model-adoption]]). Lean's namespaces nest
freely; a path that allowed `Owner::Type::member` would let the copy keep
the source's names.
