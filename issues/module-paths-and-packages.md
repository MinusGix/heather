---
title: Hierarchical module paths, package roots (<pkg>.hthr + <pkg>/), and import aliases
status: closed
labels: [frontend,syntax,elaboration,modules,design]
area: language
milestone: [none]
created: 2026-12-12
updated: 2026-12-12
---

At 601 non-test modules in `lib/`, flat global stems cause filename prefix
stutter (`bytes_level/bytes_level_from_function_ir_sound.hthr`,
`c0/k0_5_conv_neut_hi_sound.hthr`, `regex/regex_dfa.hthr`), global stem
squatting (`ownership/` claims `sound`, `io`, `body`, `atom`, `shape`), and
recursive directory walks (`loader::files_below`).

Design: `docs/language/module-paths-design.md`.

## Scope

1. **Package roots (`<pkg>.hthr` beside `<pkg>/`):** canonical module name is
   `<pkg>/<sub...>/<stem>` under a package root and flat `<stem>` elsewhere;
   `files_below` skips `<pkg>/` subtrees so submodules never squat global stems.
2. **Surface syntax (`crates/syntax`):** multi-segment `::` paths in `import` /
   `export` / `export import` / `for tactics`, optional `as <alias>` on
   imports, uppercase-segment refusal for `import option::Option;`, and
   multi-segment `written_paths`.
3. **Resolution (`crates/elab`):** `/` internally vs `::` on the surface so
   `qkey` and `split_qual` stay O(1) and unambiguous; longest-prefix module
   resolution; direct-import leaf qualifiers + `as` aliases; ambiguity-at-use
   on leaf collisions; no transitive leaf leakage.
4. **Plumbing & tooling:** `HTHMOD` wire bump, `crates/export`, CLI `--only`,
   LSP `module_name`, `scripts/lib-closures`, and a pilot migration of
   `lib/std/text/regex`.

## Related

- Extends [[modules]].
- Bulk migration tracked in [[migrate-lib-to-module-paths]].
- Packaged umbrella cost tracked in [[lazy-closure-module-loading]] and
  [[package-order-independence]].
- Follow-up ergonomics and encapsulation tracked in
  [[package-relative-imports]] and [[package-internal-visibility]].

## Log

- 2026-12-12: Landed package roots (`<pkg>.hthr` + `<pkg>/`), multi-segment `::` imports and `as` aliases, internal `/` canonical module names, longest-prefix resolution and `written_paths`, `host::is_name` canonical-path support, `HTHMOD`/`HTHIFC` bump, `crates/export`, CLI `--only`, LSP `module_name`, `scripts/lib-closures`, and pilot migration of `lib/std/text/regex`.
