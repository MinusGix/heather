pub mod owned;

use super::{HELP, check_output, diagnostic, files};
use heather_elab_v2_arena::Module;
use heather_k1::{Env, Node, wire};
use heather_k1_codegen::{ExportSpec, emit_c99_module, infer_c_abi};
use std::{collections::HashSet, fs, io, path::{Path, PathBuf}, process::Command};

pub fn run(path: &str, mut flags: &[&str]) -> Result<(), String> {
    let (mut export, mut obj, mut header, mut c, mut root) = (None, None, None, None, None);
    while let [flag, value, rest @ ..] = flags {
        let target = match *flag {
            "--export" => &mut export,
            "--obj" => &mut obj,
            "--header" => &mut header,
            "--emit-c" => &mut c,
            "--root" => &mut root,
            _ => return Err(format!("unknown build option {flag}\n{HELP}")),
        };
        if value.is_empty() || value.starts_with("--") || target.replace(*value).is_some() {
            return Err(format!("missing value or duplicate option {flag}\n{HELP}"));
        }
        flags = rest;
    }
    let (Some(name), Some(obj), []) = (export, obj, flags) else { return Err(HELP.into()) };
    let source = fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let files = files::discover(path.as_ref(), root.map(Path::new), source)?;
    let mut targets = HashSet::new();
    for out in [Some(obj), header, c].into_iter().flatten() {
        check_output(out, files.iter().map(|f| f.path.as_path()))?;
        check_target(out, &mut targets)?;
    }

    let mut module = Module::with_interning(true);
    let mut batch = Vec::new();
    for file in &files {
        let mut ast = heather_syntax_v2::parse_file(&file.text);
        ast.roots.drain(..file.imports.len());
        module.extend_with(&ast, |d| batch.push(d))
            .map_err(|e| diagnostic(&file.path.to_string_lossy(), &file.text, e.span, &e.message))?;
    }
    let id = module.lookup(name).ok_or_else(|| format!("{path}: unknown export {name}"))?;
    let mut env = Env::default();
    for decl in module.reference_batch(0, &batch).map_err(|e| format!("conversion failed: {e:?}"))? {
        env.add(&decl, wire::Limits::default().fuel).map_err(|e| format!("replay failed: {e:?}"))?;
    }
    let entry = Node::Const(id, vec![]).expr();
    let error = |e| format!("{path}: cannot export {name}: {e:?}");
    let (params, result) = infer_c_abi(&env, &entry).map_err(error)?;
    let generated = emit_c99_module(&env, &[ExportSpec {
        name, root: &entry, params: &params, result, arena: false,
    }]).map_err(error)?;

    // Stage all outputs before publishing any. Each rename stays on the
    // destination filesystem and replaces only the directory entry.
    let object = Stage::new(obj)?;
    let input = object.dir.join("module.c");
    fs::write(&input, &generated.implementation).map_err(|e| format!("{obj}: {e}"))?;
    compile(&input, &object.file())?;
    let mut staged = Vec::new();
    for (path, text) in [(header, generated.header), (c, generated.implementation)] {
        if let Some(out) = path {
            staged.push(Stage::write(out, text.as_bytes())?);
        }
    }
    staged.push(object);
    publish(staged)?;
    println!("wrote {obj} (export {name})");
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
    let parent = p.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let dir = parent.canonicalize().map_err(|e| format!("{out}: {e}"))?;
    if (p.exists() && !p.is_file()) || out.ends_with(std::path::MAIN_SEPARATOR)
        || !targets.insert(dir.join(p.file_name().ok_or("expected output file")?))
    {
        return Err(format!("{out}: expected distinct output files"));
    }
    Ok(())
}

struct Stage<'a> {
    out: &'a str,
    dir: PathBuf,
}

impl<'a> Stage<'a> {
    fn new(out: &'a str) -> Result<Self, String> {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        for i in 0..100 {
            let dir = Path::new(out).with_file_name(format!(".k1-{}-{i}", std::process::id()));
            match builder.create(&dir) {
                Ok(()) => return Ok(Self { out, dir }),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("{out}: {e}")),
            }
        }
        Err(format!("{out}: no available staging directory"))
    }

    fn write(out: &'a str, bytes: &[u8]) -> Result<Self, String> {
        let stage = Self::new(out)?;
        fs::write(stage.file(), bytes).map_err(|e| format!("{out}: {e}"))?;
        Ok(stage)
    }

    fn file(&self) -> PathBuf { self.dir.join("artifact") }
}

impl Drop for Stage<'_> {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn compile(input: &Path, object: &Path) -> Result<(), String> {
    for cc in ["cc", "gcc"] {
        let output = Command::new(cc)
            .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror", "-ffreestanding",
                "-fno-builtin", "-fno-stack-protector", "-c"])
            .arg(input.canonicalize().map_err(|e| e.to_string())?)
            .arg("-o").arg(object).output();
        match output {
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(format!("cannot run {cc}: {e}")),
            Ok(o) if o.status.success() && object.is_file() => return Ok(()),
            Ok(o) => return Err(format!("{cc} failed ({}): {}", o.status, String::from_utf8_lossy(&o.stderr))),
        }
    }
    Err("no C compiler found: install cc or gcc and add it to PATH".into())
}
