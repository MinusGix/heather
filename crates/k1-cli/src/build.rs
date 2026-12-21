pub mod owned;

use heather_k1::hash::HashSet;
use super::{Args, Workspace, check_output, files, help};
use heather_k1::{Env, Node, wire};
use heather_k1_codegen::{ExportSpec, emit_c99_module, infer_c_abi};
use std::{
    fs, io,
    path::{Path, PathBuf},
    process::Command,
};

pub fn run(flags: &[&str]) -> Result<(), String> {
    let args = Args::parse(
        flags,
        &[],
        &[
            "--export", "--obj", "--header", "--emit-c", "--root", "--opt", "--target",
        ],
    )
    .map_err(|e| help::hint("build", &e))?;
    let path = args.one()?;
    let obj = args.get("--obj").ok_or("missing --obj")?;
    let header = args.get("--header");
    let c = args.get("--emit-c");
    let root = args.get("--root");
    let opt = args.get("--opt").unwrap_or("2");
    if !matches!(opt, "0" | "1" | "2" | "3" | "s") {
        return Err(format!("invalid --opt {opt} (expected 0, 1, 2, 3 or s)"));
    }
    if args.exports.is_empty() {
        return Err("missing --export".into());
    }
    let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let files = files::discover(path.as_ref(), root.map(Path::new), source)?;
    let mut targets = HashSet::default();
    for out in [Some(obj), header, c].into_iter().flatten() {
        check_output(out, files.iter().map(|f| f.path.as_path()))?;
        check_target(out, &mut targets)?;
    }

    let checked = Workspace::new(None)?.build(&files)?;
    let linked = checked
        .link(files.iter().map(|f| f.name.as_str()))
        .map_err(|e| format!("{path}: linking failed: {e}"))?;
    let mut env = Env::default();
    for decl in &linked.decls {
        env.add(decl, wire::Limits::default().fuel)
            .map_err(|e| format!("{path}: replay failed: {e:?}"))?;
    }
    // Discovery lists the entry after all of its imports.
    let entry_module = &files.last().ok_or("expected entry file")?.name;
    let mut entries = Vec::new();
    for &name in &args.exports {
        let id = checked
            .resolve(entry_module, name)
            .map_err(|e| format!("{path}: cannot export {name}: {e}"))?
            .and_then(|sym| linked.symbols.iter().position(|s| *s == sym))
            .ok_or_else(|| format!("{path}: unknown export {name}"))? as u32;
        let entry = Node::Const(id, vec![]).expr();
        let (params, result) = infer_c_abi(&env, &entry)
            .map_err(|e| format!("{path}: cannot export {name}: {e:?}"))?;
        entries.push((name, entry, params, result));
    }
    let specs: Vec<_> = entries
        .iter()
        .map(|(name, root, params, result)| ExportSpec {
            name,
            root,
            params,
            result: *result,
            arena: false,
        })
        .collect();
    let names = args.exports.join(", ");
    let generated = emit_c99_module(&env, &specs)
        .map_err(|e| format!("{path}: cannot export {names}: {e:?}"))?;

    // Stage all outputs before publishing any. Each rename stays on the
    // destination filesystem and replaces only the directory entry.
    let object = Stage::new(obj)?;
    let input = object.dir.join("module.c");
    fs::write(&input, &generated.implementation).map_err(|e| format!("{obj}: {e}"))?;
    compile(&input, &object.file(), opt, args.get("--target"))?;
    let mut staged = Vec::new();
    for (path, text) in [(header, generated.header), (c, generated.implementation)] {
        if let Some(out) = path {
            staged.push(Stage::write(out, text.as_bytes())?);
        }
    }
    staged.push(object);
    publish(staged)?;
    println!("wrote {obj} (export {names})");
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

fn compile(input: &Path, object: &Path, opt: &str, target: Option<&str>) -> Result<(), String> {
    for cc in ["cc", "gcc"] {
        let mut cmd = Command::new(cc);
        if let Some(triple) = target {
            cmd.arg(format!("--target={triple}"));
        }
        let output = cmd
            .arg(format!("-O{opt}"))
            .args([
                "-std=c99",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-ffreestanding",
                "-fno-builtin",
                "-fno-stack-protector",
                "-c",
            ])
            .arg(input.canonicalize().map_err(|e| e.to_string())?)
            .arg("-o")
            .arg(object)
            .output();
        match output {
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("cannot run {cc}: {e}")),
            Ok(o) if o.status.success() && object.is_file() => return Ok(()),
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
