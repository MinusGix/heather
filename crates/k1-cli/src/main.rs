#![forbid(unsafe_code)]

mod build;
// Share discovery without changing the workspace dependency graph.
#[path = "../../k1-modules/src/files.rs"]
mod files;
use files::diagnostic;
use heather_elab_v2_arena::{Checked, Module};
use heather_k1::{Env, Error, Kind, wire};
use heather_syntax_v2::{self as syntax, Ast, Item};
use std::{env, fs, io::{self, Write}, path::Path, process::ExitCode, time::Instant};

const HELP: &str = "Usage:
  heather-k1 build <file.hthr> --export <fn> --obj <out.o> [--header <out.h>] [--emit-c <out.c>] [--root <dir>]
  heather-k1 build --owned <kernel> --obj <out.o> [--header <out.h>] [--emit-c <out.c>] [--cert <out.cert>]
  heather-k1 verify-cert --cert <cert> --obj <obj> --emit-c <c> [--json] [--oracle]
  heather-k1 check [--root <dir>] <file.hthr> [--wire-out <out.k1>]
  heather-k1 fmt <file.hthr> [--check|--write]
  heather-k1 wire <file.hthr> -o <out.k1>
  heather-k1 replay <file.k1w> [--arena] [--fuel <N>]
  heather-k1 parse <file.hthr>

Owned --cert writes a companion <cert>.k1w required by verify-cert.
Imports resolve from --root (default: the entry directory). Use self:: or
super:: for relative paths. Namespaces are explicit in the source.
Formatting discards comments. Replay fuel defaults to 100000000.";

enum Command<'a> {
    Check(Option<&'a str>, Option<&'a str>),
    Format(FormatMode),
    Replay(wire::Limits, bool),
    Parse,
}

enum FormatMode {
    Print,
    Check,
    Write,
}

fn main() -> ExitCode {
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
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[&str]) -> Result<(), String> {
    use Command::*;
    let (path, command) = match *args {
        ["--help" | "-h"] => {
            println!("{HELP}");
            return Ok(());
        }
        ["build", "--owned", ref args @ ..] => return build::owned::build(args),
        ["verify-cert", ref args @ ..] => return build::owned::verify(args),
        ["build", file, ref flags @ ..] => return build::run(file, flags),
        ["parse", file] => (file, Parse),
        ["check", "--root", root, file] => (file, Check(Some(root), None)),
        ["check", "--root", root, file, "--wire-out", out] => (file, Check(Some(root), Some(out))),
        ["check", "--root"] => return Err(HELP.into()),
        ["check", file] => (file, Check(None, None)),
        ["check", file, "--wire-out", out] | ["wire", file, "-o", out] => (file, Check(None, Some(out))),
        ["fmt", file] => (file, Format(FormatMode::Print)),
        ["fmt", file, "--write"] => (file, Format(FormatMode::Write)),
        ["fmt", file, "--check"] => (file, Format(FormatMode::Check)),
        ["replay", ref args @ ..] => {
            let (file, arena, fuel) = match args {
                [file] => (*file, false, None),
                [file, "--arena"] | ["--arena", file] => (*file, true, None),
                [file, "--fuel", n] => (*file, false, Some(n)),
                [file, "--arena", "--fuel", n]
                | ["--arena", file, "--fuel", n]
                | [file, "--fuel", n, "--arena"] => (*file, true, Some(n)),
                _ => return Err(HELP.into()),
            };
            let mut limits = wire::Limits::default();
            if let Some(n) = fuel {
                limits.fuel = n
                    .parse()
                    .map_err(|_| format!("invalid fuel: {n} (expected a nonnegative integer)"))?;
            }
            (file, Replay(limits, arena))
        }
        _ => return Err(HELP.into()),
    };
    let start = Instant::now();
    if let Replay(limits, arena) = command {
        return replay(path, limits, arena, start);
    }
    let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    if source.len() > u32::MAX as usize {
        return Err(format!("{path}: source exceeds 32-bit span limit"));
    }
    let ast = syntax::parse_file(&source);
    if matches!(command, Parse) {
        println!(
            "{path}: {} roots, {} errors, {} tokens, {} bytes ({:.2} ms)",
            ast.roots.len(),
            ast.errors.len(),
            ast.tokens.len(),
            source.len(),
            ms(start)
        );
    }
    if let Some(e) = ast.errors.first() {
        let message = format!("expected {}, found {:?}", e.expected, e.found);
        return Err(diagnostic(path, &source, e.span, &message));
    }
    match command {
        Format(mode) => format_file(path, &source, &ast, mode),
        Check(root, out) => {
            if ast.roots.iter().any(|&id| matches!(ast[id].kind.item, Item::Import(_))) {
                return check_project(path, root, source, out, start);
            }
            check(path, &source, &ast, out, start)
        }
        Parse => Ok(()),
        Replay(..) => unreachable!(),
    }
}

fn ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}

fn write(path: &str, bytes: &[u8]) -> Result<(), String> {
    fs::write(path, bytes).map_err(|e| format!("{path}: {e}"))
}

fn format_file(path: &str, source: &str, ast: &Ast<'_>, mode: FormatMode) -> Result<(), String> {
    let formatted = syntax::format_ast(ast);
    match mode {
        FormatMode::Print => print!("{formatted}"),
        FormatMode::Check if formatted != source => {
            return Err(format!("{path}: needs formatting"));
        }
        FormatMode::Write if formatted != source => write(path, formatted.as_bytes())?,
        _ => {}
    }
    Ok(())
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
        if temp == out { continue }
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
    Err(io::Error::new(io::ErrorKind::AlreadyExists, "no available wire temporary file"))
}

fn write_wire(path: &str, out: &str, module: &Module, batch: &[Checked]) -> Result<(), String> {
    // Both callers collect every callback from a fresh module, including imports.
    let bytes = module.reference_batch(0, batch)
        .and_then(|decls| wire::encode(&decls))
        .map_err(|e| format!("{path}: wire encoding failed: {e:?}"))?;
    publish_wire(Path::new(out), &bytes).map_err(|e| format!("{out}: {e}"))?;
    println!("wrote {out} ({} bytes)", bytes.len());
    Ok(())
}

fn check_project(
    path: &str,
    root: Option<&str>,
    source: String,
    out: Option<&str>,
    start: Instant,
) -> Result<(), String> {
    let files = files::discover(path.as_ref(), root.map(AsRef::as_ref), source)?;
    if let Some(out) = out {
        check_output(out, files.iter().map(|file| file.path.as_path()))?;
    }
    let mut module = Module::default();
    let mut decls = Vec::new();
    let mut axioms = Vec::new();
    let mut count = 0;
    for file in &files {
        let mut ast = syntax::parse_file(&file.text);
        ast.roots.drain(..file.imports.len());

        for decl in &ast.decls {
            if let Item::Axiom(h, _) = &decl.kind.item {
                axioms.push(ast[h.name.kind]);
            }
        }
        module.extend_with(&ast, |decl| {
            count += 1;
            if out.is_some() { decls.push(decl) }
        }).map_err(|e| diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message))?;
    }
    if let Some(out) = out {
        write_wire(path, out, &module, &decls)?;
    }
    println!("{path}: checked {count} declarations in {} files ({:.2} ms)", files.len(), ms(start));
    if !axioms.is_empty() {
        println!("axioms: {}", axioms.join(", "));
    }
    Ok(())
}

fn check(
    path: &str,
    source: &str,
    ast: &Ast<'_>,
    out: Option<&str>,
    start: Instant,
) -> Result<(), String> {
    if let Some(out) = out {
        check_output(out, std::iter::once(Path::new(path)))?;
    }
    let mut module = Module::default();
    let mut decls = Vec::new();
    module.extend_with(ast, |decl| {
        if out.is_some() { decls.push(decl) }
    }).map_err(|e| diagnostic(path, source, e.span, &e.message))?;
    if let Some(out) = out {
        write_wire(path, out, &module, &decls)?;
    }
    println!(
        "{path}: checked {} declarations ({:.2} ms)",
        ast.roots.len(),
        ms(start)
    );
    let axioms: Vec<_> = ast
        .roots
        .iter()
        .filter_map(|&id| match &ast[id].kind.item {
            Item::Axiom(h, _) => Some(ast[h.name.kind]),
            _ => None,
        })
        .collect();
    if !axioms.is_empty() {
        println!("axioms: {}", axioms.join(", "));
    }
    Ok(())
}

fn replay(path: &str, limits: wire::Limits, arena: bool, start: Instant) -> Result<(), String> {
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
