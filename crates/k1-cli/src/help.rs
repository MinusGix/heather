//! One table supplies the overview and each command's own page.

struct Page {
    name: &'static str,
    summary: &'static str,
    text: &'static str,
}

const PAGES: &[Page] = &[
    Page {
        name: "check",
        summary: "Check programs and proofs",
        text: "heather check <file|dir>... [options]

  --root <dir>       Directory that `import a::b;` starts from
                     (default: the directory of each checked file)
  --cache <dir>      Keep checked modules here and reuse them
  --deny-axioms      Fail if any checked file declares an axiom
  --wire-out <file>  Also write the checked declarations (one input only)
  --json             Print the summary as JSON
  --timings          Print where the time went, the slowest modules and the
                     longest chain of imports
  --profile <file>   Write every phase, module and declaration with its time,
                     as JSON
  --watch <name>     Also write what was done for this declaration of the one
                     input, in detail. `scripts/perf why` shows it

Directories select .hthr files recursively. `self::` and `super::` import
relative to the importing file. The first error is printed as
path:line:column with the source line.

  heather check --root lib --cache target/k1-cache lib/std/num.hthr",
    },
    Page {
        name: "build",
        summary: "Compile functions to a C-callable object",
        text: "heather build <file.hthr> --export <fn>... --obj <out.o> [options]

  --export <fn>      Function to export. Repeat for several
  --obj <file>       Object file to write
  --header <file>    Also write a C header
  --emit-c <file>    Also write the generated C
  --root <dir>       Import root (default: the file's directory)
  --opt <level>      0, 1, 2 (default), 3 or s
  --target <triple>  Passed to a compiler that supports --target=

heather build --owned <kernel> --obj <out.o> [--header <out.h>]
              [--emit-c <out.c>] [--cert <out.cert>]

The second form builds one of the certified kernels shipped with Heather.
--cert also writes <cert>.k1w, which verify-cert requires.",
    },
    Page {
        name: "verify-cert",
        summary: "Rebuild a certified kernel and compare it",
        text: "heather verify-cert --cert <cert> --obj <obj> --emit-c <c> [--json] [--oracle]",
    },
    Page {
        name: "fmt",
        summary: "Format source files",
        text: "heather fmt <file|dir>... [--check|--write] [--quiet]

  --write  Replace files that need formatting
  --check  Exit 1 if any file needs formatting
  --quiet  Print errors only

Without --write or --check, prints the formatted source.",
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
        out.push_str(&format!("  {:<12} {}\n", page.name, page.summary));
    }
    out.push_str("\nRun `heather <command> --help` for its options.");
    out
}

pub fn page(command: &str) -> Option<String> {
    let page = PAGES.iter().find(|p| p.name == command)?;
    Some(format!("{}\n\nUsage: {}", page.summary, page.text))
}

/// Point a mistaken invocation at the page that answers it.
pub fn hint(command: &str, message: &str) -> String {
    format!("{message}\nRun `heather {command} --help` for usage.")
}
