#![forbid(unsafe_code)]

mod args;
mod build;
mod check;
mod gc;
mod help;
mod inspect;
mod library;
mod lsp;
mod new;
mod processor;
mod project;
mod refactor;
mod replay;
mod run;
mod watch;
use args::Args;
use files::diagnostic;
use heather_k1::wire;
use heather_k1_modules::{Caches, Failures, failures, files};
use heather_syntax_v2 as syntax;
use std::{
    env, fs,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
    time::Instant,
};

/// Every command elaborates through the module builder. Without a cache or a
/// project, the checked modules live in a private directory for the length of
/// the run, except for those of the library.
struct Workspace {
    own: PathBuf,
    library: PathBuf,
    _scratch: Option<build::Scratch>,
}

impl Workspace {
    /// `--cache` keeps everything in one folder.
    fn new(cache: Option<&Path>, project: Option<PathBuf>) -> Result<Self, String> {
        if let Some(dir) = cache { return Ok(Self { own: dir.into(), library: dir.into(), _scratch: None }) }
        let scratch = project.is_none().then(build::Scratch::new).transpose()?;
        let own = project.unwrap_or_else(|| scratch.as_ref().unwrap().0.clone());
        Ok(Self { library: library::cache().unwrap_or_else(|| own.clone()), own, _scratch: scratch })
    }

    fn caches(&self) -> Caches<'_> { Caches { own: &self.own, library: &self.library } }

    /// To ask with the file `questions`, which nobody wrote.
    fn open_checked<'a>(&self, files: &'a [files::Source]) -> Result<Result<heather_k1_modules::Opened<'a>, Failures>, String> {
        match heather_k1_modules::open_files(self.caches(), files) {
            Ok(opened) => Ok(Ok(opened)),
            Err(e) => failures(e).map(Err),
        }
    }

    /// Extend an already-opened build with extra virtual modules (such as split routines and `QUESTIONS`).
    fn extend_checked<'b, 'a, 'e>(
        &self,
        base: &'b heather_k1_modules::Opened<'a>,
        extra: &'e [files::Source],
    ) -> Result<Result<heather_k1_modules::Extended<'b, 'a, 'e>, Failures>, String> {
        match base.extend(self.caches(), extra) {
            Ok(extended) => Ok(Ok(extended)),
            Err(e) => failures(e).map(Err),
        }
    }

    /// What is wrong in these files is not an error of the check itself.
    fn check(&self, files: &[files::Source], all: bool) -> Result<Result<heather_k1_modules::Build, Failures>, String> {
        let result = if all { heather_k1_modules::build_files(self.caches(), files) } else { heather_k1_modules::check_files(self.caches(), files) };
        match result {
            Ok(build) => Ok(Ok(build)),
            Err(e) => failures(e).map(Err),
        }
    }
}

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
    match heather_k1::nesting::deep(|| run(&args)) {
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
        return Err(help::overview());
    };
    // Help wins over other arguments, except after `--`.
    let asks = |a: &&&str| matches!(**a, "-h" | "--help");
    let topic = match command {
        "-h" | "--help" | "help" => rest.first().copied(),
        "-V" | "--version" if rest.is_empty() => {
            println!("heather {}", env!("CARGO_PKG_VERSION"));
            match library::find() {
                Ok(dir) => println!("library: {}", dir.display()),
                Err(e) => eprintln!("{e}"),
            }
            return Ok(());
        }
        _ if rest.iter().take_while(|a| **a != "--").any(|a| asks(&a)) => Some(command),
        _ => return dispatch(command, rest),
    };
    let text = match topic {
        Some(name) => help::page(name)
            .ok_or_else(|| help::unknown(name))?,
        None => help::overview(),
    };
    println!("{text}");
    Ok(())
}

/// The switches and options of `check`, which `watch` passes on.
const CHECK: (&[&str], &[&str]) = (&["--json", "--allow-axioms", "--timings"],
    &["--root", "--wire-out", "--cache", "--profile", "--watch"]);

fn dispatch(command: &str, rest: &[&str]) -> Result<(), String> {
    let usage = |message: String| help::hint(command, &message);
    match command {
        "build" => build::run(rest),
        "inspect" => inspect::run(
            &Args::parse(
                rest,
                &["--json", "--notes", "--strict", "--allow-axioms", "--replay", "--audit"],
                &["--proof", "--audit-fn", "--emit-proof", "--root", "--cache"],
            )
            .map_err(usage)?,
        ),
        "new" => match Args::parse(rest, &[], &[]).map_err(usage)?.paths[..] {
            [path] => new::new(path),
            _ => Err(usage("expected one name for the project, as in `heather new hello`".into())),
        },
        "processor" => processor::run(&Args::parse(rest, &["--quick"], &["--out", "--from"]).map_err(usage)?),
        "init" => match rest {
            [] => new::init(),
            _ => Err(usage("`heather init` takes nothing: it works on this folder. `heather new <name>` makes a folder.".into())),
        },
        "run" => {
            // All that follows the function or the file belongs to it.
            let mut at = 0;
            while let Some(option) = rest.get(at).filter(|a| a.starts_with('-')) { at += if *option == "--profile" { 2 } else { 1 } }
            let (options, call) = rest.split_at(at.min(rest.len()));
            let options = Args::parse(options, &["--timings"], &["--profile"]).map_err(usage)?;
            let code = check::measured(&options, || match call {
                [] => run::program(None, &[]),
                [file, args @ ..] if file.ends_with(".hthr") => run::program(Some(file), args),
                [function, args @ ..] => run::run(function, args),
            })?;
            if code != 0 {
                std::process::exit(code);
            }
            Ok(())
        }
        "watch" => {
            let args = Args::parse(rest, CHECK.0, CHECK.1).map_err(usage)?;
            watch::run(rest, args.get("--root"))
        }
        "wire" => {
            let args = Args::parse(rest, &["--allow-axioms"], &["-o", "--root"]).map_err(usage)?;
            args.one()?;
            check::run(&args, Some(args.get("-o").ok_or("missing -o")?))
        }
        "check" => {
            let args = Args::parse(rest, CHECK.0, CHECK.1).map_err(usage)?;
            check::run(&args, args.get("--wire-out"))
        }
        "lsp" => {
            let args = Args::parse(rest, &["--worker", "--supervised"], &["--memory-gib", "--timeout-secs", "--cache"]).map_err(usage)?;
            lsp::run(&args)
        }
        "find-usages" => {
            let args = Args::parse(rest, &["--allow-errors", "--json"], &["--in", "--root", "--cache"]).map_err(usage)?;
            refactor::run_find_usages(&args)
        }
        "rename" => {
            let args = Args::parse(
                rest,
                &["--to-method", "--comments", "--allow-errors", "--dry-run", "--diff", "--write", "--json"],
                &["--in", "--root", "--cache", "--prefix", "--batch"],
            ).map_err(usage)?;
            refactor::run_rename(&args)
        }
        "gc" => {
            let args = Args::parse(rest, &["--dry-run"], &[]).map_err(usage)?;
            gc::run(args.one()?, args.has("--dry-run"))
        }
        "parse" => {
            let args = Args::parse(rest, &[], &[]).map_err(usage)?;
            process_file(args.one()?, None)
        }
        "fmt" => {
            let args = Args::parse(rest, &["--check", "--write", "--quiet"], &[]).map_err(usage)?;
            if args.has("--check") && args.has("--write") {
                return Err("--check and --write conflict".into());
            }
            let files = if args.paths.is_empty() { Args::collect(&project::current()?.src())? } else { args.files()? };
            let mut errors: Vec<_> = files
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
            let args = Args::parse(
                rest, &["--arena", "--partial", "--allow-axioms", "--json"], &["--fuel", "--max-nodes"],
            ).map_err(usage)?;
            // A file can hold a whole library. All of std is over a million nodes.
            let mut limits = wire::Limits {
                nodes: 8_000_000, elements: 16_000_000, offsets: 8_000_000, ..wire::Limits::default()
            };
            if let Some(n) = args.get("--fuel") {
                limits.fuel = n
                    .parse()
                    .map_err(|_| format!("invalid fuel: {n} (expected a nonnegative integer)"))?;
            }
            if let Some(n) = args.get("--max-nodes") {
                limits.nodes = n.parse().map_err(|_| {
                    format!("invalid --max-nodes: {n} (expected an integer from 0 to {})", u32::MAX)
                })?;
            }
            replay::run(
                args.one()?,
                limits,
                args.has("--arena"),
                args.has("--partial"),
                args.has("--allow-axioms"),
                args.has("--json"),
                Instant::now(),
            )
        }
        _ => Err(help::unknown(command)),
    }
}

fn process_file(path: &str, fmt: Option<&Args>) -> Result<(), String> {
    let start = Instant::now();
    let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    if source.len() > u32::MAX as usize {
        return Err(format!("{path}: source exceeds 32-bit span limit"));
    }
    let report = |e: &syntax::Error| {
        let message = e.describe(&source);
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
