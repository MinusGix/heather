pub(super) mod native;
mod place;
mod report;

use heather_k1::hash::HashSet;
use super::{Args, Workspace, check_output, files, help, processor, project};
use heather_k1::{Expr, Node, wire};
use std::{fs, io, path::{Path, PathBuf}};

/// A function to compile.
pub(super) struct Export<'a> {
    /// The module that has it.
    pub entry: PathBuf,
    /// Its name there.
    pub name: &'a str,
    /// What was written before the name, such as `main::`.
    pub prefix: &'a str,
    /// Puts a message at the place that asked for it.
    pub refuse: Box<dyn Fn(&str) -> String + 'a>,
}

impl<'a> Export<'a> {
    /// `module::function` in a project or in the library.
    pub(super) fn named(path: &'a str, roots: &files::Roots, refuse: Box<dyn Fn(&str) -> String + 'a>) -> Result<Self, String> {
        let names: Vec<_> = path.split("::").collect();
        // The longest module, since a function may have a namespace.
        let found = (1..names.len()).rev().find_map(|n| Some((roots.locate(&names[..n])?, n)));
        let Some((entry, n)) = found else {
            let [function] = names[..] else {
                let module = &names[..names.len() - 1];
                return Err(refuse(&format!("there is no module `{}`{}", module.join("::"), roots.no_module(module))))
            };
            return Err(refuse(&format!("`{function}` needs its module, as in `main::{function}`")))
        };
        let at = names[..n].iter().map(|name| name.len() + 2).sum::<usize>();
        Ok(Self { entry, name: &path[at..], prefix: &path[..at], refuse })
    }
}

pub fn run(flags: &[&str]) -> Result<(), String> {
    // `--report=NAME` is about one function.
    let named = flags.iter().find_map(|f| f.strip_prefix("--report="));
    let flags: Vec<_> = flags.iter().map(|&f| if f.starts_with("--report=") { "--report" } else { f }).collect();
    let args = Args::parse(
        &flags,
        &["--report", "--json", "--timings", "--pie"],
        &[
            "--export", "--obj", "--header", "--rust", "--out", "--stack", "--proof", "--root", "--cache", "--without", "--profile", "--processor",
        ],
    )
    .map_err(|e| help::hint("build", &e))?;
    super::check::measured(&args, || all(&args, named))
}

fn all(args: &Args, named: Option<&str>) -> Result<(), String> {
    let report = match (args.has("--report"), args.has("--json"), named) {
        (false, true, _) => return Err(help::hint("build", "--json prints the report, so it needs --report")),
        (_, true, Some(_)) => return Err(help::hint("build", "--json has all functions, so --report takes no name with it")),
        (false, ..) => Reporting::Nothing,
        (_, true, _) => Reporting::Json,
        (_, _, Some(name)) => Reporting::One(name),
        _ => Reporting::Short,
    };
    let stack = match args.get("--stack") {
        None | Some("system") => native::program::StackMode::System,
        Some("segment") => native::program::StackMode::Segment,
        Some(other) => return Err(help::hint("build", &format!("unknown --stack `{other}`: expected `system` or `segment`"))),
    };
    let options = native::program::Options { stack, pie: args.has("--pie") };
    // What is said about an object file or about a program makes no sense for the other.
    let only = |options: &[&str], needs: &str| match options.iter().find(|option| args.has(option)) {
        Some(option) => Err(format!("{option} is for {needs}")),
        None => Ok(()),
    };
    let object = || only(&["--obj", "--header", "--rust", "--report", "--json"], "an object file, and no function is exported. Name one with --export");
    let program = || only(&["--out", "--stack", "--pie"], "a program, which `fn main` becomes if nothing is exported");
    // Without a file, build what the project has.
    if args.paths.is_empty() && args.get("--root").is_none() {
        let project = project::current().map_err(|e| if e == project::NO_PROJECT {
            format!("{e}
To compile a file that is in no project, name it: `heather build file.hthr`. `heather build --help` says more.")
        } else { e })?;
        let roots = project.roots()?;
        let mut exports = Vec::new();
        for path in &args.exports { exports.push(Export::named(path, &roots, Box::new(str::to_owned))?) }
        if args.exports.is_empty() {
            for text in &project.exports { exports.push(Export::named(&text.text, &roots, Box::new(|m| project.refuse(text, m)))?) }
        }
        let main = project.src().join("main.hthr");
        let has_main = args.exports.is_empty() && has_main(&main);
        if exports.is_empty() && !has_main {
            return Err(format!("this project has nothing to build. For a program, write `fn main` in src/main.hthr:\n\nimport std::std;\nimport std::world::output;\n\nfn main(out: &mut Output) {{ let _ := out.write(b\"Hello!\\n\"); }}\n
To call functions from C, name them in {}:\n\n[build]\nexports = [\"main::sum\"]", files::label(&project.dir.join(project::FILE))))
        }
        let processor = processor::chosen(args.get("--processor"), Some(&project))?;
        if exports.is_empty() { object()? }
        if !has_main { program()? }
        if has_main && !exports.is_empty() && args.has("--proof") {
            return Err("this project has a program and functions for C, and --proof takes one of them. Name src/main.hthr for the program, or a function with --export".into())
        }
        let target = project.target();
        fs::create_dir_all(&target).map_err(|e| format!("{}: {e}", files::label(&target)))?;
        let workspace = Workspace::new(args.get("--cache").map(Path::new), Some(target.join("cache")))?;
        if !exports.is_empty() {
            let made = |ending| files::label(&target.join(format!("{}.{ending}", project.name)));
            let (obj, header) = (made("o"), made("h"));
            let out = Output { obj: args.get("--obj").unwrap_or(&obj), header: Some(args.get("--header").unwrap_or(&header)), rust: args.get("--rust"), proof: args.get("--proof"), report, without: args.get("--without"), processor: &processor };
            build(&workspace, &roots, &exports, &out)?;
        }
        if has_main {
            let file = files::label(&target.join(&project.name));
            build_program(&workspace, &roots, &main_of(&main), args.get("--out").unwrap_or(&file), args.get("--proof"), options, report == Reporting::Json)?
        }
        return Ok(())
    }
    let path = args.one()?;
    let work = project::work(args)?;
    let processor = processor::chosen(args.get("--processor"), work[0].project.as_ref())?;
    let (roots, workspace) = (&work[0].roots, Workspace::new(args.get("--cache").map(Path::new), work[0].cache())?);
    if args.exports.is_empty() {
        let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
        if !native::program::there(&source) { return Err(format!("{path} has no `fn main`, which would become a program. To compile other functions for C, name them with --export")) }
        object()?;
        // In a project beside all else that is built, and otherwise in this folder.
        let stem = Path::new(path).file_stem().unwrap_or_default().to_string_lossy();
        let file = match &work[0].project {
            Some(project) => {
                fs::create_dir_all(project.target()).map_err(|e| format!("{}: {e}", files::label(&project.target())))?;
                files::label(&project.target().join(if stem == "main" { &project.name } else { &*stem }))
            }
            None => stem.into(),
        };
        return build_program(&workspace, roots, &main_of(Path::new(path)), args.get("--out").unwrap_or(&file), args.get("--proof"), options, false)
    }
    program()?;
    let obj = args.get("--obj").ok_or("missing --obj")?;
    let exports: Vec<_> = args.exports.iter()
        .map(|&name| Export { entry: path.into(), name, prefix: "", refuse: Box::new(move |message: &str| format!("{path}: {message}")) }).collect();
    let out = Output { obj, header: args.get("--header"), rust: args.get("--rust"), proof: args.get("--proof"), report, without: args.get("--without"), processor: &processor };
    build(&workspace, roots, &exports, &out)
}

/// Whether a file is there and has a `main`.
fn has_main(path: &Path) -> bool { fs::read_to_string(path).is_ok_and(|source| native::program::there(&source)) }

/// The function that a program starts with.
pub(super) fn main_of(path: &Path) -> Export<'static> {
    let label = files::label(path);
    Export { entry: path.into(), name: "main", prefix: "", refuse: Box::new(move |message: &str| format!("{label}: {message}")) }
}

fn build_program(workspace: &Workspace, roots: &files::Roots, main: &Export<'_>, out: &str, proof: Option<&str>, options: native::program::Options, quiet: bool) -> Result<(), String> {
    let written: Vec<_> = [Some(out), proof].into_iter().flatten().collect();
    check_targets(&written, &files::discover_all(&[main.entry.as_path()], roots.clone())?)?;
    let made = native::program::make(workspace, roots, main, proof.is_some(), options)?;
    let program = Stage::write(out, &made.file)?;
    #[cfg(unix)]
    fs::set_permissions(program.file(), std::os::unix::fs::PermissionsExt::from_mode(0o755)).map_err(|e| format!("{out}: {e}"))?;
    let mut staged = vec![program];
    if let Some(proof) = proof { staged.push(Stage::write(proof, made.proof.as_bytes())?) }
    publish(staged)?;
    if !quiet { println!("{}\nwrote {}", native::program::report(), written.join(", ")) }
    Ok(())
}

struct Output<'a> { obj: &'a str, header: Option<&'a str>, rust: Option<&'a str>, proof: Option<&'a str>, report: Reporting<'a>, without: Option<&'a str>, processor: &'a str }

/// How much of what the optimizer says is printed.
#[derive(Clone, Copy, PartialEq)]
enum Reporting<'a> { Nothing, Short, One(&'a str), Json }

fn build(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'_>], out: &Output<'_>) -> Result<(), String> {
    let mut entries: Vec<_> = exports.iter().map(|export| export.entry.as_path()).collect();
    entries.dedup();
    let files = files::discover_all(&entries, roots.clone())?;
    let written: Vec<_> = [Some(out.obj), out.header, out.rust, out.proof].into_iter().flatten().collect();
    check_targets(&written, &files)?;
    let mut names = Vec::new();
    for Export { name, refuse, .. } in exports {
        let short = native::short(name);
        if names.contains(&short) { return Err(refuse(&format!("two exports are called {short}, and C needs different names"))) }
        if let Some(why) = native::bad_name(short) { return Err(refuse(&format!("cannot compile {name}: {why}"))) }
        names.push(short)
    }
    let made = native::build(workspace, roots, exports, native::Wishes { keep_proof: out.proof.is_some(), want_rust: out.rust.is_some(), report: out.report != Reporting::Nothing, without: out.without })?;
    let mut staged = vec![Stage::write(out.obj, &made.object)?];
    for (path, text) in [(out.header, &made.header), (out.rust, &made.rust), (out.proof, &made.proof)] {
        if let Some(out) = path { staged.push(Stage::write(out, text.as_bytes())?) }
    }
    publish(staged)?;
    if out.report != Reporting::Json { println!("{}\nwrote {} (export {})", native::report(&made, names.len()), written.join(", "), names.join(", ")) }
    let (reports, failed): (Vec<_>, Vec<_>) = made.reports.into_iter().partition(Result::is_ok);
    let reports: Vec<_> = reports.into_iter().flatten().collect();
    for why in failed.into_iter().filter_map(Result::err) { eprintln!("{why}") }
    match out.report {
        Reporting::Nothing => {}
        Reporting::Short => print!("\n{}{}", report::short(&reports), processor::says(out.processor)),
        Reporting::One(name) => match reports.iter().find(|r| r.path == name || r.name == name) {
            Some(r) => print!("\n{}", r.long()),
            None => return Err(format!("--report={name}: there is no such function here. The report is about {}", reports.iter().map(|r| r.path.as_str()).collect::<Vec<_>>().join(", "))),
        },
        Reporting::Json => print!("{}", report::json(&reports, out.processor)),
    }
    Ok(())
}

fn publish(staged: Vec<Stage<'_>>) -> Result<(), String> {
    for stage in staged {
        fs::rename(stage.file(), stage.out).map_err(|e| format!("{}: {e}", stage.out))?;
    }
    Ok(())
}

/// None of them is a source, and no two are the same file.
fn check_targets(written: &[&str], sources: &[files::Source]) -> Result<(), String> {
    let mut targets = HashSet::default();
    written.iter().try_for_each(|out| {
        check_output(out, sources.iter().map(|f| f.path.as_path()))?;
        check_target(out, &mut targets)
    })
}

fn check_target(out: &str, targets: &mut HashSet<PathBuf>) -> Result<(), String> {
    let p = Path::new(out);
    let parent = p
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let dir = parent.canonicalize().map_err(|e| format!("{out}: {e}"))?;
    if (p.exists() && !p.is_file())
        || out.ends_with(std::path::MAIN_SEPARATOR)
        || !targets.insert(dir.join(p.file_name().ok_or("expected output file")?))
    {
        return Err(format!("{out}: expected distinct output files"));
    }
    Ok(())
}

pub(super) struct Stage<'a> {
    out: &'a str,
    pub(super) dir: PathBuf,
}

/// Create an unused directory beside a path, readable only by this user.
fn private_dir(beside: &Path) -> io::Result<PathBuf> {
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    for i in 0..100 {
        let dir = beside.with_file_name(format!(".k1-{}-{i}", std::process::id()));
        match builder.create(&dir) {
            Ok(()) => return Ok(dir),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(io::Error::other("no available staging directory"))
}

/// A temporary directory removed with everything in it.
pub(super) struct Scratch(pub PathBuf);

impl Scratch {
    pub(super) fn new() -> Result<Self, String> {
        let base = std::env::temp_dir();
        let dir = private_dir(&base.join("scratch"));
        dir.map(Self).map_err(|e| format!("{}: {e}", base.display()))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl<'a> Stage<'a> {
    pub(super) fn new(out: &'a str) -> Result<Self, String> {
        let dir = private_dir(Path::new(out)).map_err(|e| format!("{out}: {e}"))?;
        Ok(Self { out, dir })
    }

    fn write(out: &'a str, bytes: &[u8]) -> Result<Self, String> {
        let stage = Self::new(out)?;
        fs::write(stage.file(), bytes).map_err(|e| format!("{out}: {e}"))?;
        Ok(stage)
    }

    fn file(&self) -> PathBuf {
        self.dir.join("artifact")
    }
}

impl Drop for Stage<'_> {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}
