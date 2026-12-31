//! One table supplies the overview and each command's own page.

use heather_k1_modules::files::nearest;

struct Page {
    name: &'static str,
    summary: &'static str,
    text: &'static str,
}

const PAGES: &[Page] = &[
    Page {
        name: "new",
        summary: "Start a project in a new folder",
        text: "heather new <name>

Creates the folder with a heather.toml, a .gitignore and src/main.hthr, which
has a function and a proof about it. In the folder, `heather check`,
`heather run` and `heather build` need no options.",
    },
    Page {
        name: "init",
        summary: "Make this folder a project",
        text: "heather init

As `heather new`, in a folder that exists. Files that are there stay as they
are. Without any .hthr file in src, you get the same starter.",
    },
    Page {
        name: "check",
        summary: "Check programs and proofs",
        text: "heather check [<file|dir>...] [options]

In a project, checks every file in src, or only the ones you name.
Files with axioms are refused by default; pass --allow-axioms to allow them.

  --allow-axioms     Allow files that declare or emit axioms (still listed)
  --json             Print the summary as JSON
  --root <dir>       Directory that `import a::b;` starts from (default: src of
                     the file's project, or the file's own directory)
  --cache <dir>      Keep checked modules here and reuse them (default: the
                     project's target/cache, and ~/.cache/heather for those of
                     the library)
  --wire-out <file>  Also write the checked declarations (one input only)
  --timings          Print where the time went, the slowest modules and the
                     longest chain of imports
  --profile <file>   Write every phase, module and declaration with its time,
                     as JSON
  --watch <name>     Also write what was done for this declaration of the one
                     input, in detail. `scripts/perf why` shows it

`import std::…;` reads Heather's library, which `heather --version` shows.
Directories select .hthr files recursively. `self::` and `super::` import
relative to the importing file.

Every error and every ?hole is printed as path:line:column with the source
line, 100 of them at most, and then how many there are. What uses something
with an error gets no error of its own: a note names it. A file that imports
one with errors isn't checked.

  heather check
  heather check src/main.hthr",
    },
    Page {
        name: "watch",
        summary: "Check again whenever a file changes",
        text: "heather watch [<file|dir>...] [options]

Takes what `heather check` takes, and waits for changes in the project, or in
the --root directory. Press Ctrl-C to stop.",
    },
    Page {
        name: "run",
        summary: "Start a program, or call a function",
        text: "heather run [options] [<file.hthr>]
       heather run [options] <module::function> [<argument>...]
       heather run [options] <file.hthr>::<function> [<argument>...]

Compiles `fn main` of a file and starts it. Without a file that is
src/main.hthr of the project. The exit status is the program's.

With a function, compiles it, calls it and prints the answer. An argument is a number, true or false, or
a list of numbers such as 10,20,12.

A function on machine words, Bool and lists of words, such as u64 and List<u8>,
gets the same machine code as from `heather build`. Any other is refused, and the
message says why.

  --timings         Print where the time went
  --profile <file>  Write every phase and module with its time, as JSON

  heather run main::sum 10,20,12",
    },
    Page {
        name: "build",
        summary: "Write a program, or an object file for C",
        text: "heather build [options]
       heather build <file.hthr> [--out <program>] [options]
       heather build <file.hthr> --export <fn>... --obj <out.o> [options]

`fn main` becomes a program for Linux on x86-64, without a linker. It is lent
its output, and can return its exit status or a Result<Unit, Error>:

  import std::std;
  import std::world::output;

  fn main(out: &mut Output) → u8 {
      match out.write(b\"Hello!\\n\") {
          Ok(_) => 0,
          Err(_) => 1,
      }
  }

In a project, compiles `main` of src/main.hthr to target/<name>, and the
functions that heather.toml lists to target/<name>.o, with a C header:

  [build]
  exports = [\"main::sum\"]

  --out <file>       Program to write (default: the name of the file)
  --stack <mode>     Where the program's call stack lives: `system` (default,
                     the kernel stack) or `segment` (a dedicated zero-file-byte
                     BSS segment, independent of `RLIMIT_STACK`)
  --pie              Write a zero-relocation static PIE executable (`ET_DYN` +
                     `DF_1_PIE`, no dynamic interpreter), proved for any valid
                     ASLR load bias
  --export <fn>      Function to export to C. Repeat for several
  --extern <fn>[=<sym>]
                     Call `<fn>` as an external `SHN_UNDEF` symbol (`R_X86_64_PLT32`)
                     provided by another `.o`/`.a` instead of compiling its body into
                     this object file (optional `=<sym>` sets the ELF symbol name)
  --obj <file>       Object file to write, for Linux on x86-64
  --header <file>    Also write a C header
  --rust <file>      Also write Rust Edition 2024 FFI bindings
  --archive <file>   Pack the object file into a Unix/GNU `.a` static archive
                     with a proved `\"/\"` symbol index (with or without `--obj`)
  --contract <file>  Also write the proved system contract (`[checked]`,
                     `[standard]`, `[presumed]`)
  --note             Embed proved `HEATHER` ELF notes (compact system contract
                     and pre-emission source receipt): page-0 `PT_NOTE` (0
                     extra pages) on executables, `.note.heather` on objects
  --proof <file>     Also write the proof about the program or the object file,
                     as a module that `heather check` can check again
  --report           Also say how well the optimizer did: a line for each function,
                     and which facts would have helped most
  --report=<fn>      All about one function: each step, what is left in its loops,
                     and each fact that would help, such as `x <= 255`
  --report --json    All about each function, for a script, and nothing else
  --without <rule>   Compile without this rule of the optimizer, to see what it
                     brings. The report has the names
  --processor <p>    What things cost: golden_cove, zen3, or a file that
                     `heather processor` wrote (default: `processor` in
                     heather.toml, and else golden_cove everywhere). No choice
                     of the compiler rests on it yet
  --root <dir>       Import root (default: as for `heather check`)
  --cache <dir>      Keep checked modules here (default: as for `heather check`)
  --timings          Print where the time went
  --profile <file>   Write every phase and module with its time, as JSON

Functions on machine words, Bool and lists of words, such as u64 and List<u8>,
get machine code that is proved to do what they say. If one can't be compiled
yet, nothing is written, and the message says why. A Nat can be larger than any
register, so a function on Nat is refused: use a word.",
    },
    Page {
        name: "inspect",
        summary: "Inspect ELF64 binaries, notes, archives, and verify proofs",
        text: "heather inspect <file> [options]

Validates an ELF64 executable, static PIE, relocatable `.o`, or GNU/SysV `.a`
archive against Heather's proved ELF64 Layer-2 specification (error codes 0..25),
reports W^X / NX-stack / RELRO / PIE posture, symbols, and embedded `HEATHER` /
`GNU` ELF notes, and optionally verifies a certificate or audits foreign x86-64
functions.

Embedded ELF notes are labeled as unverified claims until checked with `--proof`.

  --json               Emit the full inspection report as JSON
  --notes              Print decoded ELF note payloads in full
  --strict             Exit non-zero on deep ELF errors, W^X violations, or
                       missing NX-stack metadata
  --proof <file.hthr>  Verify `<file>` byte-for-byte against a Heather proof
                       certificate checked by the kernel
  --replay             Also replay `--proof` through the standalone kernel checker
  --allow-axioms       Allow `--proof` certificates that import `extern C fn`
                       axioms (still listed)
  --audit              Audit every x86-64 function in an `.o` object via `lib/x86`
                       and check generated zero-axiom proofs in the kernel
  --audit-fn <sym>     Audit one specific x86-64 function symbol in an `.o` object
  --emit-proof <file>  Write the kernel-checked foreign audit certificate to `<file>`
                       (verifiable later with `heather inspect <obj.o> --proof <file>`)
  --root <dir>         Import root for `--proof` (default: as for `heather check`)
  --cache <dir>        Cache directory for `--proof` and `--audit`",
    },
    Page {
        name: "processor",
        summary: "Measure what this processor takes for each thing",
        text: "heather processor [--out <file>] [--from <profile>] [--quick]

Runs about 60 short loops, for four seconds, and writes a profile of this
processor: how many additions it does in a cycle, how long a load takes, what a
wrong guess costs. It says what things cost, and not which instructions there
are. Nothing else should run meanwhile. Linux on x86-64 only.

  --out <file>      The profile (default: processor.toml)
  --from <profile>  A profile of a processor like this one, for what a few loops
                    don't show: golden_cove, zen3, or a file
                    (default: by the maker of this processor)
  --quick           Look only once. Good enough to see that it works

`processor = \"processor.toml\"` under [build] in a project's heather.toml, or
`heather build --processor processor.toml`, takes it.",
    },
    Page {
        name: "fmt",
        summary: "Format source files",
        text: "heather fmt [<file|dir>...] [--check|--write] [--quiet]

In a project, formats every file in src if you name none.

  --write  Replace files that need formatting
  --check  Exit 1 if any file needs formatting
  --quiet  Print errors only

Without --write or --check, prints the formatted source.",
    },
    Page {
        name: "lsp",
        summary: "Start the language server over stdio",
        text: "heather lsp [--cache <dir>] [--memory-gib <N>] [--timeout-secs <N>]

Speaks the Language Server Protocol over standard input and output for editors
such as Zed and VS Code. Runs checking in a capped worker process and restarts
it automatically if a declaration hits a memory or time limit.

  --cache <dir>       Keep checked modules of files in no project here (default:
                      a folder that is removed when the server ends)
  --memory-gib <N>    Virtual memory limit for the worker in GiB (default: 8)
  --timeout-secs <N>  Per-declaration time limit in seconds (default: 30)",
    },
    Page {
        name: "find-usages",
        summary: "Find exact semantic usages of a symbol across the workspace",
        text: "heather find-usages <file:line:col | Symbol::path> [options]

Finds all exact references to a local variable, function, theorem, type,
constructor, method, or field using the elaborator's semantic resolution.

  --in <file|mod>   Limit symbol-path lookup to a file or module
  --root <dir>      Import root (default: src of the current project, or the
                    file's directory)
  --cache <dir>     Reuse checked modules in this cache directory
  --allow-errors    Fall back to syntactic/module-graph resolution with warnings
                    when a candidate file fails to parse or elaborate
  --json            Emit usages and warnings as JSON",
    },
    Page {
        name: "rename",
        summary: "Rename or move symbols safely across the workspace",
        text: "heather rename <file:line:col | Symbol::path> <NewName | Ns::NewName> [options]
       heather rename --prefix <old_>=<Ns::> --in <file|mod> [options]
       heather rename --batch <old1=new1,... | @specfile> [options]

Plans exact cross-file renames, namespace moves (`Ns::NewName`), type rename
cascades, and optional dot-call rewrites (`--to-method`). Defaults to safe
`--dry-run`; pass `--diff` to preview a unified diff or `--write` to apply.

  --in <file|mod>   Limit symbol-path or `--prefix` lookup to a file or module
  --root <dir>      Import root (default: as for `heather check`)
  --cache <dir>     Reuse checked modules in this cache directory
  --prefix <p=q>    Rename every declaration starting with `p` in `--in` to `q`
  --batch <spec>    Apply a comma-separated list (or `@file`) of `old=new` pairs
  --to-method       Rewrite `f(x, y)` / `T::f(x, y)` into `x.f(y)` when moving
                    into type `T`'s namespace
  --comments        Also update unambiguous occurrences in `//` comments
  --allow-errors    Continue with warnings and syntactic fallback on broken files
  --dry-run         Show planned edits without modifying files (default)
  --diff            Print a unified diff without modifying files
  --write           Apply planned edits to disk
  --json            Emit edits, summary, and warnings as JSON",
    },
    Page {
        name: "wire",
        summary: "Write a file and its imports as kernel declarations",
        text: "heather wire <file.hthr> -o <out.k1> [--root <dir>] [--cache <dir>] [--only <name>] [--allow-axioms]

  --only <name>   Write just this declaration of the file and all the types,
                  definitions and proofs it depends on. Include its namespace.

The entire file and its imports are checked. Axioms anywhere in them are
refused unless --allow-axioms is passed.",
    },
    Page {
        name: "replay",
        summary: "Check a declaration file with a kernel alone",
        text: "heather replay <file.k1> [--arena] [--fuel <N>] [--partial] [--allow-axioms] [--json]

  --arena         Use the fast kernel instead of the small reference kernel
  --fuel <N>      Reduction limit for each declaration, or for the whole file
                  with --arena (default 100000000)
  --partial       Succeed even if some proofs reached a limit
  --allow-axioms  Succeed even if the file contains kernel axioms (still listed)

Files with kernel axioms are refused by default. The reference kernel lists
each proof it could not finish, and whatever rests on one. Those proofs are
not independently checked.",
    },
    Page {
        name: "parse",
        summary: "Parse a file and print its size",
        text: "heather parse <file.hthr>",
    },
    Page {
        name: "gc",
        summary: "Remove unused registry files from a cache",
        text: "heather gc <cache-dir> [--dry-run]

Stop every process that uses the cache first.",
    },
];

pub fn overview() -> String {
    let mut out = String::from("Usage: heather <command> [options]\n\nCommands:\n");
    for page in PAGES {
        // The rest is for tools, and for looking into Heather itself.
        if page.name == "wire" { out.push_str("\nFor tools:\n") }
        out.push_str(&format!("  {:<12} {}\n", page.name, page.summary));
    }
    out.push_str("\nStart with `heather new hello`. Run `heather <command> --help` for its options.");
    out
}

pub fn unknown(command: &str) -> String {
    match nearest(command, PAGES.iter().map(|page| page.name)) {
        Some(near) => format!("unknown command {command}\nDid you mean `heather {near}`?"),
        None => format!("unknown command {command}\n\n{}", overview()),
    }
}

pub fn page(command: &str) -> Option<String> {
    let page = PAGES.iter().find(|p| p.name == command)?;
    Some(format!("{}\n\nUsage: {}", page.summary, page.text))
}

/// Point a mistaken invocation at the page that answers it.
pub fn hint(command: &str, message: &str) -> String {
    format!("{message}\nRun `heather {command} --help` for usage.")
}
