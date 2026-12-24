mod native;
pub mod owned;

use heather_k1::hash::HashSet;
use super::{Args, Workspace, check_output, files, help, project};
use heather_k1_modules::{Build, Linked};
use heather_k1::{Env, Expr, Node, wire};
use heather_k1_codegen::{AbiType, C99Module, Error, ExportSpec, emit_c99_module, infer_c_abi};
use std::{
    ffi::OsStr,
    fs, io,
    path::{Path, PathBuf},
    process::Command,
};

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

/// What a function takes and gives, as far as C can say it.
pub(super) struct Function { pub root: Expr, pub params: Vec<AbiType>, pub result: AbiType }

pub(super) struct Program { linked: Linked, env: Env, pub functions: Vec<Function> }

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

impl Program {
    pub(super) fn new(workspace: &Workspace, files: &[files::Source], exports: &[Export<'_>]) -> Result<Self, String> {
        let checked = workspace.build(files)?;
        let mut linked = checked
            .link(files.iter().map(|f| f.name.as_str()))
            .map_err(|e| format!("linking failed: {e}"))?;
        let mut ids = Vec::new();
        for Export { entry, name, prefix, refuse } in exports {
            let entry = entry.canonicalize().map_err(|e| format!("{}: {e}", entry.display()))?;
            let module = &files.iter().find(|file| file.path == entry).ok_or("expected entry file")?.name;
            let id = checked
                .resolve(module, name)
                .map_err(|e| refuse(&format!("cannot compile {name}: {e}")))?
                .and_then(|sym| linked.symbols.iter().position(|s| *s == sym))
                .ok_or_else(|| {
                    let known = checked.modules[module].declarations().iter().map(|d| d.name.as_str());
                    let hint = files::nearest(name, known).map_or(String::new(), |near| format!("\nDid you mean `{prefix}{near}`?"));
                    refuse(&format!("{} has no function `{name}`{hint}", files::label(&entry)))
                })? as u32;
            ids.push(id);
        }
        linked.keep(ids.iter().copied()).map_err(|e| e.to_string())?;
        let mut env = Env::default();
        for decl in &linked.decls {
            env.add(decl, wire::Limits::default().fuel).map_err(|e| format!("replay failed: {e:?}"))?;
        }
        let mut program = Self { linked, env, functions: Vec::new() };
        for (Export { name, refuse, .. }, id) in exports.iter().zip(ids) {
            if program.env.decl(id).is_ok_and(|entry| entry.univ_params > 0) {
                return Err(refuse(&format!("cannot compile {name}: it works for any type, and C needs a particular one\nWrite a function for the type that you want, such as List<Nat>, and let it call `{name}`.")))
            }
            let root = Node::Const(id, vec![]).expr();
            let (params, result) = infer_c_abi(&program.env, &root)
                .map_err(|e| refuse(&format!("cannot compile {name}: {}", program.refusal(&e))))?;
            program.functions.push(Function { root, params, result })
        }
        Ok(program)
    }

    /// The functions in C under these names. With `arena`, the caller gives
    /// them memory and learns why one stopped.
    pub(super) fn c(&self, names: &[&str], arena: bool) -> Result<C99Module, String> { self.c_of(&self.functions, names, arena) }

    fn c_of(&self, functions: &[Function], names: &[&str], arena: bool) -> Result<C99Module, String> {
        let specs: Vec<_> = functions.iter().zip(names)
            .map(|(f, name)| ExportSpec { name, root: &f.root, params: &f.params, result: f.result, arena }).collect();
        emit_c99_module(&self.env, &specs).map_err(|e| self.refusal(&e))
    }

    /// Say which declaration stands in the way of compiling a function.
    fn refusal(&self, error: &Error) -> String {
        let symbol = |id: &u32| self.linked.symbols.get(*id as usize);
        let name = |id: &u32| symbol(id).map_or(format!("#{id}"), |s| format!("{}::{}", s.module, s.name));
        match error {
            Error::Axiom(id) => format!("it rests on the axiom `{}`, which has no code", name(id)),
            // The sealed arithmetic behind the tactics, which `*` and most
            // recursion by a measure rest on.
            Error::Opaque(id) if symbol(id).is_some_and(|s| s.module.starts_with('#')) =>
                "it uses `*`, or `decreases` in a way that can't be compiled yet".into(),
            Error::Opaque(id) => format!("it computes with `{}`, which is a theorem and has no code", name(id)),
            Error::Unsupported("expected Nat, Bool or List<Nat>") => "a compiled function takes and gives only Nat, Bool and List<Nat>".into(),
            Error::Unsupported("C export name") => "C has another meaning for this name. Rename the function".into(),
            Error::Unsupported(what) => format!("it uses something that can't be compiled yet ({what})"),
            other => format!("{other:?}"),
        }
    }
}

pub fn run(flags: &[&str]) -> Result<(), String> {
    let args = Args::parse(
        flags,
        &["--missing-facts"],
        &[
            "--export", "--obj", "--header", "--proof", "--root", "--cache", "--emit-c", "--opt", "--target",
        ],
    )
    .map_err(|e| help::hint("build", &e))?;
    let opt = args.get("--opt");
    if let Some(opt) = opt && !matches!(opt, "0" | "1" | "2" | "3" | "s") {
        return Err(format!("invalid --opt {opt} (expected 0, 1, 2, 3 or s)"));
    }
    // Without a file, build what the project lists.
    if args.paths.is_empty() && args.get("--root").is_none() {
        let project = project::current().map_err(|e| if e == project::NO_PROJECT {
            format!("{e}
To compile a function of a file that is in no project, see `heather build --help`.")
        } else { e })?;
        let roots = project.roots()?;
        let mut exports = Vec::new();
        for path in &args.exports { exports.push(Export::named(path, &roots, Box::new(str::to_owned))?) }
        if args.exports.is_empty() {
            for text in &project.exports { exports.push(Export::named(&text.text, &roots, Box::new(|m| project.refuse(text, m)))?) }
        }
        if exports.is_empty() {
            return Err(format!("{} lists no functions to build. Name them there, and `heather build` compiles them for C:\n\n[build]\nexports = [\"main::sum\"]",
                files::label(&project.dir.join(project::FILE))))
        }
        let target = project.target();
        fs::create_dir_all(&target).map_err(|e| format!("{}: {e}", files::label(&target)))?;
        let made = |ending| files::label(&target.join(format!("{}.{ending}", project.name)));
        let (obj, header) = (made("o"), made("h"));
        let out = Output { obj: args.get("--obj").unwrap_or(&obj), header: Some(args.get("--header").unwrap_or(&header)), proof: args.get("--proof"), c: args.get("--emit-c"), opt, target: args.get("--target"), missing: args.has("--missing-facts") };
        return build(&Workspace::new(Some(args.get("--cache").map_or(target.join("cache"), PathBuf::from).as_path()))?, &roots, &exports, &out)
    }
    let path = args.one()?;
    let obj = args.get("--obj").ok_or("missing --obj")?;
    if args.exports.is_empty() {
        return Err("missing --export".into());
    }
    let work = project::work(&args)?;
    let exports: Vec<_> = args.exports.iter()
        .map(|&name| Export { entry: path.into(), name, prefix: "", refuse: Box::new(move |message: &str| format!("{path}: {message}")) }).collect();
    let out = Output { obj, header: args.get("--header"), proof: args.get("--proof"), c: args.get("--emit-c"), opt, target: args.get("--target"), missing: args.has("--missing-facts") };
    build(&Workspace::new(args.get("--cache").map(PathBuf::from).or(work[0].cache()).as_deref())?, &work[0].roots, &exports, &out)
}

/// The files to write. `c`, `opt` and `target` are for the way through C.
struct Output<'a> { missing: bool, obj: &'a str, header: Option<&'a str>, proof: Option<&'a str>, c: Option<&'a str>, opt: Option<&'a str>, target: Option<&'a str> }

impl<'a> Output<'a> {
    /// An option that asks for C.
    fn asks_for_c(&self) -> Option<&'static str> {
        [(self.c, "--emit-c"), (self.opt, "--opt"), (self.target, "--target")].into_iter().find_map(|(given, name)| given.map(|_| name))
    }
}

/// The parts of a function's type that say which compiler can have it. The C
/// generator knows `Nat`, `Bool` and `List<Nat>`, and the compiler in Heather
/// machine words, `Bool` and buffers of words.
struct Uses { numbers: bool, others: bool }

impl Uses {
    fn of(build: &Build, module: &str, name: &str) -> Option<Self> {
        let symbol = build.resolve(module, name).ok()??;
        let owner = build.modules.get(&symbol.module)?;
        let mut ty = &owner.declarations().iter().find(|d| d.name == symbol.name)?.ty;
        let mut uses = Self { numbers: false, others: false };
        let is = |e: &Expr, name: &str| matches!(&**e, Node::Const(id, _) if owner.symbol(*id).is_some_and(|s| s.name == name));
        loop {
            let (part, rest) = match &**ty { Node::Pi(a, b) => (a, Some(b)), _ => (ty, None) };
            match &**part {
                Node::Nat => uses.numbers = true,
                Node::App(f, x) if is(f, "List") && matches!(**x, Node::Nat) => uses.numbers = true,
                _ => uses.others |= !is(part, "Bool"),
            }
            let Some(rest) = rest else { return Some(uses) };
            ty = rest;
        }
    }
}

fn build(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'_>], out: &Output<'_>) -> Result<(), String> {
    let mut entries: Vec<_> = exports.iter().map(|export| export.entry.as_path()).collect();
    entries.dedup();
    let files = files::discover_all(&entries, roots.clone())?;
    let mut targets = HashSet::default();
    let written: Vec<_> = [Some(out.obj), out.header, out.proof, out.c].into_iter().flatten().collect();
    for out in &written {
        check_output(out, files.iter().map(|f| f.path.as_path()))?;
        check_target(out, &mut targets)?;
    }
    let mut names = Vec::new();
    for Export { name, refuse, .. } in exports {
        let short = name.rsplit("::").next().unwrap();
        if names.contains(&short) { return Err(refuse(&format!("two exports are called {short}, and C needs different names"))) }
        names.push(short)
    }
    let checked = workspace.build(&files)?;
    let mut uses = Vec::new();
    for Export { entry, name, refuse, .. } in exports {
        let entry = entry.canonicalize().map_err(|e| format!("{}: {e}", entry.display()))?;
        let file = files.iter().find(|f| f.path == entry).ok_or("expected entry file")?;
        if native::is_spec(&file.text, name) { return Err(refuse(&format!("cannot compile {name}: it is a `spec fn`, which is only for proofs"))) }
        uses.push(Uses::of(&checked, &file.name, name))
    }
    let find = |holds: fn(&Uses) -> bool| uses.iter().position(|u| u.as_ref().is_some_and(holds));
    let numbers = find(|u| u.numbers);
    // A name that isn't there is refused on the way through C, too.
    if numbers.is_none() && out.asks_for_c().is_none() && uses.iter().all(Option::is_some) {
        for (Export { refuse, .. }, name) in exports.iter().zip(&names) {
            if let Some(why) = native::bad_name(name) { return Err(refuse(&format!("cannot compile {name}: {why}"))) }
        }
        let made = native::build(workspace, roots, exports, &names, out.proof.is_some(), out.missing)?;
        let mut staged = vec![Stage::write(out.obj, &made.object)?];
        for (path, text) in [(out.header, made.header), (out.proof, made.proof)] {
            if let Some(out) = path { staged.push(Stage::write(out, text.as_bytes())?) }
        }
        publish(staged)?;
        println!("{}\nwrote {} (export {})", native::report(&names), written.join(", "), names.join(", "));
        if out.missing { println!("\nFacts that would have helped the optimizer:\n{}", made.facts.join("\n")) }
        return Ok(())
    }
    if let (Some(number), Some(other)) = (numbers, find(|u| u.others && !u.numbers)) {
        return Err((exports[other].refuse)(&format!("{} works with numbers of type Nat, which only the way through C has, and {} doesn't. Build them into two files", exports[number].name, exports[other].name)))
    }
    if let Some(option) = out.proof.map(|_| "--proof").or(out.missing.then_some("--missing-facts")) {
        return Err(format!("{option} needs functions on machine words and buffers. {}", match (out.asks_for_c(), numbers) {
            (Some(option), _) => format!("{option} asks for C, and nothing proves what a C compiler does."),
            (_, Some(i)) => format!("{} works with Nat, and goes through C, where nothing is proved.", exports[i].name),
            _ => String::new(),
        }))
    }
    let program = Program::new(workspace, &files, exports)?;
    let why = match (numbers, out.asks_for_c()) {
        (Some(i), _) => format!("{} works with Nat, which has no code of its own yet", exports[i].name),
        (_, Some(option)) => format!("{option} asks for C"),
        // Nothing goes through C without one of these reasons.
        _ => return Err("the types of these functions aren't known".into()),
    };
    let generated = program.c(&names, false).map_err(|e| {
        // One at a time, to say which one can't be compiled.
        let alone = |i: &usize| program.c_of(&program.functions[*i..=*i], &names[*i..=*i], false).is_err();
        match (0..names.len()).find(alone) {
            Some(i) => (exports[i].refuse)(&format!("cannot compile {}: {e}", exports[i].name)),
            None => format!("cannot compile {}: {e}", names.join(", ")),
        }
    })?;

    // Stage all outputs before publishing any. Each rename stays on the
    // destination filesystem and replaces only the directory entry.
    let object = Stage::new(out.obj)?;
    let input = object.dir.join("module.c");
    fs::write(&input, &generated.implementation).map_err(|e| format!("{}: {e}", out.obj))?;
    let input = input.canonicalize().map_err(|e| e.to_string())?;
    let mut flags: Vec<_> = ["-std=c99", "-Wall", "-Wextra", "-Werror", "-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-c"].map(OsStr::new).into();
    flags.push(input.as_os_str());
    compile(&flags, &object.file(), out.opt.unwrap_or("2"), out.target)?;
    let mut staged = Vec::new();
    for (path, text) in [(out.header, generated.header), (out.c, generated.implementation)] {
        if let Some(out) = path {
            staged.push(Stage::write(out, text.as_bytes())?);
        }
    }
    staged.push(object);
    publish(staged)?;
    println!("Nothing is proved about this object file: {why}, so it went through C.");
    println!("wrote {} (export {})", written.join(", "), names.join(", "));
    Ok(())
}

fn publish(staged: Vec<Stage<'_>>) -> Result<(), String> {
    for stage in staged {
        fs::rename(stage.file(), stage.out).map_err(|e| format!("{}: {e}", stage.out))?;
    }
    Ok(())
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

pub(super) fn compile(args: &[&OsStr], out: &Path, opt: &str, target: Option<&str>) -> Result<(), String> {
    for cc in ["cc", "gcc"] {
        let mut cmd = Command::new(cc);
        if let Some(triple) = target {
            cmd.arg(format!("--target={triple}"));
        }
        let output = cmd.arg(format!("-O{opt}")).args(args).arg("-o").arg(out).output();
        match output {
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("cannot run {cc}: {e}")),
            Ok(o) if o.status.success() && out.is_file() => return Ok(()),
            Ok(o) => {
                let context = target
                    .map(|t| format!(" with --target={t} (check compiler support)"))
                    .unwrap_or_default();
                return Err(format!(
                    "{cc} failed{context} ({}): {}",
                    o.status,
                    String::from_utf8_lossy(&o.stderr)
                ));
            }
        }
    }
    Err("no C compiler found: install cc or gcc and add it to PATH".into())
}
