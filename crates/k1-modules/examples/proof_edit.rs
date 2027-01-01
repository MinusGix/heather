//! Edit a single non-exporting module with a fixed set of imports.
//! Usage: proof_edit TEMPLATE.hthr [--out NEW_DIR [--only PATH]] [BUFFER.hthr ...]
//! With no buffers on the command line, read one path per line from stdin.
//! Specify --out to also save standalone proof files in request order.
//! With --only, export only submissions of that path. An editor can
//! check many buffers and then save a repaired proof in the same session.
use heather_k1::{nesting, wire};
use heather_k1_modules::{EditSession, files, open_files};
use std::{env, fs, io::{self, BufRead, Write}, path::Path, process::ExitCode, time::Instant};

fn check(session: &mut EditSession<'_>, path: &str, out: Option<&Path>, i: usize) -> io::Result<(usize, u128)> {
    let text = fs::read_to_string(path)?;
    let start = Instant::now();
    let proof = session.check(&text)?;
    let micros = start.elapsed().as_micros();
    if proof.symbols().is_empty() {
        return Err(io::Error::other("no declarations in edit"))
    }
    if let Some(dir) = out {
        let wire = proof.wire()?;
        fs::File::create_new(dir.join(format!("{i}.k1")))?.write_all(&wire)?;
    }
    Ok((proof.symbols().len(), micros))
}

fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let Some((name, rest)) = args.split_first() else {
        return Err("expected TEMPLATE.hthr [--out NEW_DIR [--only PATH]] [BUFFER.hthr ...]".into())
    };
    let (out, paths) = match rest {
        [flag, dir, paths @ ..] if flag == "--out" => (Some(Path::new(dir)), paths),
        [flag] if flag == "--out" => return Err("expected a new directory after --out".into()),
        paths => (None, paths),
    };
    let (only, paths) = match paths {
        [flag, ..] if flag == "--only" && out.is_none() => return Err("--only requires --out".into()),
        [flag, path, paths @ ..] if flag == "--only" => (Some(path.as_str()), paths),
        [flag] if flag == "--only" => return Err("expected a buffer path after --only".into()),
        paths => (None, paths),
    };
    let start = Instant::now();
    let roots = files::Roots::new(Path::new("."), &Ok("lib".into()))?;
    let files = files::discover_all(&[Path::new(name)], roots)?;
    let template = files.iter().find(|f| f.entry).ok_or("no template")?;
    let base = open_files(Path::new("target/k1-cache"), &files)?;
    let limits = wire::Limits {
        nodes: 8_000_000, elements: 16_000_000, offsets: 8_000_000, fuel: 3_000_000_000,
        ..wire::Limits::default()
    };
    let failed = base.with_edits(&template.name, limits, |session| {
        if let Some(dir) = out { fs::create_dir(dir)? }
        let mut stdout = io::stdout().lock();
        writeln!(stdout, "ready\t{}\t{}", session.imports(), start.elapsed().as_micros())?;
        stdout.flush()?;
        let mut count = 0;
        let mut failed = 0;
        let mut visit = |path: &str| -> io::Result<()> {
            count += 1;
            let save = out.filter(|_| only.is_none_or(|name| name == path));
            match check(session, path, save, count) {
                Ok((n, micros)) => writeln!(stdout, "checked\t{count}\t{n}\t{micros}")?,
                Err(error) => {
                    failed += 1;
                    eprintln!("{path}: {error}");
                    writeln!(stdout, "rejected\t{count}")?;
                }
            }
            stdout.flush()
        };
        if paths.is_empty() {
            for line in io::stdin().lock().lines() { visit(&line?)? }
        } else {
            for path in paths { visit(path)? }
        }
        Ok(failed)
    })?;
    if failed > 0 { return Err(format!("{failed} buffers rejected").into()) }
    Ok(())
}

fn main() -> ExitCode {
    nesting::deep(|| match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => { eprintln!("{e}"); ExitCode::FAILURE }
    })
}
