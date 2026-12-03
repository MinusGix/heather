# Native Support Library Discovery

`heather compile-x86`, `heather reflect`, and `heather warm-native` require a
coherent native proof support corpus (the import closure of
`function_ir_compile` and the verified lowering/optimizer/refusal modules,
listed in `crates/cli/src/native/support.rs` and verified by
`scripts/lib-closures`).

Rather than embedding those `.hthr` files into the `heather` binary with
`include_str!`, the CLI loads them from disk at run time. Plain checking
(`heather check`) does not carry or initialize the native support corpus, and
editing `lib/` files does not recompile or relink `heather`.

## Discovery Order

When `compile-x86`, `reflect`, or `warm-native` runs, the CLI locates the
support library root directory (the directory containing `std/` and `native/`)
using the following explicit precedence:

1. **`--support-dir <dir>`** — CLI flag (relative paths resolved against the
   invocation's working directory). Authoritative: if `<dir>` does not exist or
   is missing any manifest file, the command fails immediately without falling
   through.
2. **`HEATHER_LIB_DIR`** — environment variable (when set and non-empty;
   relative paths resolved against the working directory). Authoritative: a
   missing or incomplete directory fails immediately. In daemon mode the client
   forwards its own `HEATHER_LIB_DIR` to the daemon as `--support-dir`, so the
   daemon's startup environment never leaks into client requests.
3. **Installed sibling layout** — `<exe>/../share/heather/lib`, resolved from
   the running executable's path (following symlinks via `current_exe()`, so
   installed prefixes such as `/usr/local/bin/heather` or Nix store outputs
   resolve to their paired `share/heather/lib`). If that directory exists, it is
   authoritative and must contain the complete manifest.
4. **Working-directory `lib/`** — `<cwd>/lib`, selected when it exists and
   contains Heather library sentinels
   (`native/function_ir/function_ir_compile.hthr` or `std/core/logic.hthr`),
   matching `heather check` and `heather write-elf`'s default repository layout.

If none of the four steps locates a support library (for example, a lone copied
`heather` binary invoked outside a checkout without `--support-dir` or
`HEATHER_LIB_DIR`), the command fails with an explicit missing-library error
naming the checked locations and configuration options. Packaging must install
`lib/` at `<prefix>/share/heather/lib` (or wrap the binary with
`HEATHER_LIB_DIR`) to support native compilation out of tree.

## Coherence and Soundness Boundary

- **Single coherent corpus**: every module in `SUPPORT` is read from the one
  resolved root and hashed with SHA-256 on load. Missing any single file in the
  manifest aborts the command.
- **No silent substitution**: user `-L` search paths and files adjacent to the
  source module cannot silently replace a module in the selected support corpus.
  If a user's closure resolves a support module name to a file whose bytes
  differ from the selected support corpus (or creates an ambiguous module name
  on `-L`), the command refuses the build before checking or emitting output.
- **Canonical cache identity**: loaded support modules retain their canonical
  logical `lib/...` paths and `lib/std` lint profile so semantic module images
  and declaration verdicts share the same keys across `heather check`, the
  library gate, and out-of-tree `compile-x86` runs.
