#![forbid(unsafe_code)]

mod args;
mod build;
mod check;
mod gc;
use args::Args;
use files::diagnostic;
use heather_k1::{Env, Error, Kind, wire};
use heather_k1_modules::files;
use heather_syntax_v2 as syntax;
use std::{
    env, fs,
    io::{self, Write},
    path::Path,
    process::ExitCode,
    time::Instant,
};

const HELP: &str = "Usage:
  heather-k1 build <file.hthr> --export <fn>... --obj <out.o> [--opt <0|1|2|3|s>] [--target <triple>] [--header <out.h>] [--emit-c <out.c>] [--root <dir>]
  heather-k1 build --owned <kernel> --obj <out.o> [--header <out.h>] [--emit-c <out.c>] [--cert <out.cert>]
  heather-k1 verify-cert --cert <cert> --obj <obj> --emit-c <c> [--json] [--oracle]
  heather-k1 check <file|dir>... [--root <dir>] [--cache <dir>] [--deny-axioms] [--json] [--wire-out <out.k1>]
  heather-k1 gc <cache-dir> [--dry-run]
  heather-k1 fmt <file|dir>... [--check|--write] [--quiet]
  heather-k1 wire <file.hthr> -o <out.k1> [--root <dir>]
  heather-k1 replay <file.k1w> [--arena] [--fuel <N>] [--json]
  heather-k1 parse <file.hthr>

Owned --cert writes a companion <cert>.k1w required by verify-cert.
Imports resolve from --root (default: the entry directory). Use self:: or
super:: for relative paths. Namespaces are explicit in the source.
Directories select .hthr files recursively. Wire output requires one entry.
Use gc only with exclusive access to a trusted, offline cache.
Formatting preserves // comments. Replay fuel defaults to 100000000.";

pub fn entry() -> ExitCode {
    let Ok(args) = env::args_os()
        .skip(1)
        .map(|s| s.into_string())
        .collect::<Result<Vec<_>, _>>()
    else {
        eprintln!("expected UTF-8 arguments");
        return ExitCode::FAILURE;
    };
    let args: Vec<_> = args.iter().map(String::as_str).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            if !message.is_empty() {
                eprintln!("{message}");
            }
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[&str]) -> Result<(), String> {
    let Some((&command, rest)) = args.split_first() else {
        return Err(HELP.into());
    };
    match command {
        "-h" | "--help" if rest.is_empty() => {
            println!("{HELP}");
            Ok(())
        }
        "build" if rest.first() == Some(&"--owned") => build::owned::build(&rest[1..]),
        "verify-cert" => build::owned::verify(rest),
        "build" => build::run(rest),
        "wire" => {
            let args = Args::parse(rest, &[], &["-o", "--root"])?;
            check::run(&args, Some(args.get("-o").ok_or("missing -o")?))
        }
        "check" => {
            let args = Args::parse(
                rest,
                &["--json", "--deny-axioms"],
                &["--root", "--wire-out", "--cache"],
            )?;
            check::run(&args, args.get("--wire-out"))
        }
        "gc" => {
            let args = Args::parse(rest, &["--dry-run"], &[])?;
            gc::run(args.one()?, args.has("--dry-run"))
        }
        "parse" => {
            let args = Args::parse(rest, &[], &[])?;
            process_file(args.one()?, None)
        }
        "fmt" => {
            let args = Args::parse(rest, &["--check", "--write", "--quiet"], &[])?;
            if args.has("--check") && args.has("--write") {
                return Err("--check and --write conflict".into());
            }
            let mut errors: Vec<_> = args
                .files()?
                .iter()
                .filter_map(|file| process_file(file, Some(&args)).err())
                .collect();
            if errors.is_empty() {
                Ok(())
            } else {
                errors.retain(|message| !message.is_empty());
                Err(errors.join("\n"))
            }
        }
        "replay" => {
            let args = Args::parse(rest, &["--arena", "--json"], &["--fuel"])?;
            let mut limits = wire::Limits::default();
            if let Some(n) = args.get("--fuel") {
                limits.fuel = n
                    .parse()
                    .map_err(|_| format!("invalid fuel: {n} (expected a nonnegative integer)"))?;
            }
            replay(
                args.one()?,
                limits,
                args.has("--arena"),
                args.has("--json"),
                Instant::now(),
            )
        }
        _ => Err(format!("unknown command {command}\n{HELP}")),
    }
}

fn process_file(path: &str, fmt: Option<&Args>) -> Result<(), String> {
    let start = Instant::now();
    let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    if source.len() > u32::MAX as usize {
        return Err(format!("{path}: source exceeds 32-bit span limit"));
    }
    let report = |e: &syntax::Error| {
        let message = format!("expected {}, found {:?}", e.expected, e.found);
        diagnostic(path, &source, e.span, &message)
    };
    let Some(args) = fmt else {
        let ast = syntax::parse_file(&source);
        println!(
            "{path}: {} roots, {} errors, {} tokens, {} bytes ({:.2} ms)",
            ast.roots.len(),
            ast.errors.len(),
            ast.tokens.len(),
            source.len(),
            ms(start)
        );
        return ast.errors.first().map_or(Ok(()), |e| Err(report(e)));
    };
    let formatted = syntax::format_source(&source).map_err(|e| report(&e))?;
    if args.has("--check") {
        if formatted != source {
            return Err(if args.has("--quiet") {
                String::new()
            } else {
                format!("{path}: needs formatting")
            });
        }
    } else if args.has("--write") {
        if formatted != source {
            fs::write(path, formatted).map_err(|e| format!("{path}: {e}"))?
        }
    } else if !args.has("--quiet") {
        print!("{formatted}")
    }
    Ok(())
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}

fn check_output<'a>(out: &str, sources: impl Iterator<Item = &'a Path>) -> Result<(), String> {
    let target = match fs::metadata(out) {
        Ok(meta) => meta,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
        Err(e) => return Err(format!("{out}: {e}")),
    };
    for path in sources {
        let source = fs::metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
        #[cfg(unix)]
        let aliases = {
            use std::os::unix::fs::MetadataExt;
            (source.dev(), source.ino()) == (target.dev(), target.ino())
        };
        // Without portable file IDs, conservatively reject identical copies too.
        #[cfg(not(unix))]
        let aliases = source.len() == target.len()
            && fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?
                == fs::read(out).map_err(|e| format!("{out}: {e}"))?;
        if aliases {
            return Err(format!("{out}: output would overwrite the source"));
        }
    }
    Ok(())
}

fn publish_wire(out: &Path, bytes: &[u8]) -> io::Result<()> {
    for attempt in 0..100 {
        let temp = out.with_file_name(format!(".k1-{}-{attempt}.tmp", std::process::id()));
        if temp == out {
            continue;
        }
        let mut file = match fs::File::create_new(&temp) {
            Ok(file) => file,
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        };
        let result = file.write_all(bytes);
        drop(file);
        // Only replace the directory entry, even if out changed after check_output.
        let result = result.and_then(|()| fs::rename(&temp, out));
        if result.is_err() {
            let _ = fs::remove_file(temp);
        }
        return result;
    }
    Err(io::Error::new(
        io::ErrorKind::AlreadyExists,
        "no available wire temporary file",
    ))
}

fn replay(
    path: &str,
    limits: wire::Limits,
    arena: bool,
    json: bool,
    start: Instant,
) -> Result<(), String> {
    let bytes = fs::read(path).map_err(|e| format!("{path}: {e}"))?;
    let (entries, axioms) = if arena {
        // Share intermediate terms during conversion too. Wave 4 otherwise exhausts default fuel.
        k1_arena::replay_with_interning(&bytes, limits, true)
    } else {
        wire::replay(&bytes, limits).map(|env| (env.len(), count_axioms(&env)))
    }
    .map_err(|e| {
        let reason = match e {
            Error::Fuel => format!("fuel exhausted (limit {})", limits.fuel),
            Error::Wire => "malformed wire data or size limit exceeded".into(),
            _ => format!("kernel rejected declaration: {e:?}"),
        };
        format!("{path}: replay failed: {reason}")
    })?;
    if json {
        let mode = if arena { "arena" } else { "ref" };
        println!(
            r#"{{"entries":{entries},"axioms":{axioms},"elapsed_ms":{:.3},"mode":"{mode}"}}"#,
            ms(start)
        );
        return Ok(());
    }
    println!("{path}: replayed {} entries ({:.2} ms)", entries, ms(start));
    if axioms > 0 {
        println!("axioms: {axioms}");
    }
    Ok(())
}

fn count_axioms(env: &Env) -> usize {
    (0..env.len() as u32)
        .filter(|&id| matches!(env.decl(id).unwrap().kind, Kind::Axiom))
        .count()
}
