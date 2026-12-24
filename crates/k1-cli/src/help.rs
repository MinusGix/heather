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

  --deny-axioms      Fail if any checked file declares an axiom
  --json             Print the summary as JSON
  --root <dir>       Directory that `import a::b;` starts from (default: src of
                     the file's project, or the file's own directory)
  --cache <dir>      Keep checked modules here and reuse them (default: the
                     project's target/cache)
  --wire-out <file>  Also write the checked declarations (one input only)
  --timings          Print where the time went, the slowest modules and the
                     longest chain of imports
  --profile <file>   Write every phase, module and declaration with its time,
                     as JSON
  --watch <name>     Also write what was done for this declaration of the one
                     input, in detail. `scripts/perf why` shows it

`import std::…;` reads Heather's library, which `heather --version` shows.
Directories select .hthr files recursively. `self::` and `super::` import
relative to the importing file. The first error is printed as
path:line:column with the source line.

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
        summary: "Call a function and print the answer",
        text: "heather run <module::function> [<argument>...]
       heather run <file.hthr>::<function> [<argument>...]

Compiles the function with the C compiler and calls it. An argument is a
number, true or false, or a list of numbers such as 10,20,12.

  heather run main::sum 10,20,12",
    },
    Page {
        name: "build",
        summary: "Compile functions to an object file for C",
        text: "heather build [options]
       heather build <file.hthr> --export <fn>... --obj <out.o> [options]

In a project, compiles the functions that heather.toml lists to
target/<name>.o, with a C header beside it:

  [build]
  exports = [\"main::sum\"]

  --export <fn>      Function to export. Repeat for several
  --obj <file>       Object file to write, for Linux on x86-64
  --header <file>    Also write a C header
  --proof <file>     Also write the proof about the object file, as a module
                     that `heather check` can check again
  --missing-facts    Also say which facts would have made the code better, such
                     as `x <= 255`. After an `if` that tests one, it is known
  --root <dir>       Import root (default: as for `heather check`)
  --cache <dir>      Keep checked modules here (default: as for `heather check`)

Functions on machine words, Bool and lists of words, such as u64 and List<u8>,
get machine code that is proved to do what they say. If one can't be compiled
yet, nothing is written, and the message says why.

Functions on Nat still go through a C compiler, which nothing proves. The
output says so. These options ask for that way:

  --emit-c <file>    Also write the generated C
  --opt <level>      0, 1, 2 (default), 3 or s
  --target <triple>  Passed to a compiler that supports --target=

heather build --owned <kernel> --obj <out.o> [--header <out.h>]
              [--emit-c <out.c>] [--cert <out.cert>]

The last form builds one of the certified kernels shipped with Heather.
--cert also writes <cert>.k1w, which verify-cert requires.",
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
        name: "verify-cert",
        summary: "Rebuild a certified kernel and compare it",
        text: "heather verify-cert --cert <cert> --obj <obj> --emit-c <c> [--json] [--oracle]",
    },
    Page {
        name: "wire",
        summary: "Write a file and its imports as kernel declarations",
        text: "heather wire <file.hthr> -o <out.k1> [--root <dir>]",
    },
    Page {
        name: "replay",
        summary: "Check a declaration file with a kernel alone",
        text: "heather replay <file.k1> [--arena] [--fuel <N>] [--partial] [--json]

  --arena     Use the fast kernel instead of the small reference kernel
  --fuel <N>  Reduction limit for each declaration, or for the whole file
              with --arena (default 100000000)
  --partial   Succeed even if some proofs reached a limit

The reference kernel lists each proof it could not finish, and whatever
rests on one. Those proofs are not independently checked.",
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
        if page.name == "verify-cert" { out.push_str("\nFor tools:\n") }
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
