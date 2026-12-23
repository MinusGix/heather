//! `heather run` compiles one function, calls it and prints the answer.
use super::{Workspace, build::{self, Export, Program, Scratch}, files, project};
use heather_k1_codegen::AbiType;
use std::{fs, path::Path, process::Command};

const NAME: &str = "heather_run";
/// What a program gets in one call, and the longest list it can give back.
const SLOTS: usize = 1 << 24;
const ANSWERS: usize = 1 << 20;

fn kind(ty: AbiType) -> &'static str {
    match ty {
        AbiType::U64 => "a number",
        AbiType::Bool => "true or false",
        AbiType::U64Slice => "a list such as 10,20,12",
        AbiType::Value => "a value",
    }
}

/// The C text of an argument, and what has to be declared for it.
fn argument(i: usize, ty: AbiType, text: &str) -> Option<(String, String)> {
    let number = |text: &str| text.trim().parse::<u64>().ok().map(|n| format!("UINT64_C({n})"));
    match ty {
        AbiType::U64 => Some((String::new(), number(text)?)),
        AbiType::Bool => matches!(text, "true" | "false").then(|| (String::new(), text.to_owned())),
        AbiType::U64Slice => {
            let text = text.trim();
            let items = text.strip_prefix('[').and_then(|t| t.strip_suffix(']')).unwrap_or(text);
            if items.trim().is_empty() { return Some((String::new(), "NULL, 0".into())) }
            let items = items.split(',').map(number).collect::<Option<Vec<_>>>()?;
            Some((format!("    static const uint64_t x{i}[] = {{{}}};\n", items.join(", ")), format!("x{i}, {}", items.len())))
        }
        AbiType::Value => None,
    }
}

pub fn run(function: &str, args: &[&str]) -> Result<(), String> {
    let refuse = |message: &str| message.to_owned();
    // `file.hthr::f` works anywhere, and `module::f` in a project.
    let (work, export) = match function.find(".hthr::") {
        Some(at) => {
            let (file, name) = (&function[..at + 5], &function[at + 7..]);
            let paths = super::Args::parse(&[file], &[], &[])?;
            let work = project::work(&paths)?.pop().ok_or("expected one file")?;
            (work, Export { entry: file.into(), name, prefix: &function[..at + 7], refuse: Box::new(refuse) })
        }
        None => {
            let project = project::current().map_err(|e| if e == project::NO_PROJECT {
                format!("{e}\nTo run a function of a file that is in no project, name both: `heather run file.hthr::{function}`.")
            } else { e })?;
            let roots = project.roots()?;
            let export = Export::named(function, &roots, Box::new(refuse))?;
            (project::Work { project: Some(project), roots, files: vec![] }, export)
        }
    };
    let sources = files::discover_all(&[&export.entry], work.roots.clone())?;
    let program = Program::new(&Workspace::new(work.cache().as_deref())?, &sources, &[export])?;
    let (params, result) = (&program.functions[0].params, program.functions[0].result);
    if params.len() != args.len() {
        let wants = if params.is_empty() { "no arguments".into() } else { params.iter().map(|ty| kind(*ty)).collect::<Vec<_>>().join(", then ") };
        return Err(format!("{function} takes {wants}. You gave {}.", if args.is_empty() { "nothing".into() } else { args.join(" ") }))
    }
    let (mut declared, mut passed) = (String::new(), vec!["&arena".to_owned()]);
    for (i, (&ty, text)) in params.iter().zip(args).enumerate() {
        let (declaration, value) = argument(i, ty, text).ok_or_else(|| format!("`{text}` is not {}, which {function} takes{}.", kind(ty),
            if params.len() == 1 { String::new() } else { format!(" as argument {}", i + 1) }))?;
        declared += &declaration;
        passed.push(value)
    }
    let print = match result {
        AbiType::Bool => "puts(answer ? \"true\" : \"false\");",
        AbiType::U64Slice => {
            declared += &format!("    static uint64_t out[{ANSWERS}];\n");
            passed.push(format!("out, {ANSWERS}"));
            "putchar('['); for (size_t i = 0; i < answer; i++) printf(i ? \", %\" PRIu64 : \"%\" PRIu64, out[i]); puts(\"]\");"
        }
        _ => "printf(\"%\" PRIu64 \"\\n\", answer);",
    };
    let main = format!("#include <inttypes.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include \"module.h\"\nint main(void) {{\n{declared}    \
        Arena arena = {{malloc({SLOTS} * sizeof(Slot)), {SLOTS}, OK}};\n    if (!arena.slots) return 10 + NO_SPACE;\n    \
        {} answer = {NAME}({});\n    if (arena.fault) return 10 + arena.fault;\n    {print}\n    return 0;\n}}\n",
        match result { AbiType::Bool => "bool", AbiType::U64Slice => "size_t", _ => "uint64_t" }, passed.join(", "));
    let c = program.c(&[NAME], true).map_err(|e| format!("cannot run {function}: {e}"))?;
    let dir = Scratch::new()?;
    let put = |name: &str, text: &str| { let path = dir.0.join(name); fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?; Ok::<_, String>(path) };
    put("module.h", &c.header)?;
    let (module, main) = (put("module.c", &c.implementation)?, put("main.c", &main)?);
    let exe = dir.0.join("program");
    build::compile(&["-std=c99".as_ref(), module.as_os_str(), main.as_os_str()], &exe, "2", None)?;
    stopped(function, &exe)
}

fn stopped(function: &str, exe: &Path) -> Result<(), String> {
    let status = Command::new(exe).status().map_err(|e| format!("cannot run {}: {e}", exe.display()))?;
    // The order of the faults in runtime.h.
    let why = match status.code() {
        Some(0) => return Ok(()),
        Some(11) => "it needs more memory than `heather run` gives it",
        Some(12) => "a number, in the answer or on the way to it, is too big for 64 bits",
        Some(14) => "its calls are nested too deep",
        _ => return Err(format!("{function} stopped: {status}")),
    };
    Err(format!("{function} stopped: {why}."))
}
