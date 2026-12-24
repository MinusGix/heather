//! `heather run` compiles one function, calls it and prints the answer. As with
//! `heather build`, the types decide which compiler that is.
mod start;

use super::{Workspace, build::{self, Export, Program, Scratch, Uses, native::{self, Compiled, Type}}, files, project};
use start::{Answer, Argument};
use heather_k1_codegen::AbiType;
use std::{fs, path::Path, process::Command};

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
    let workspace = Workspace::new(None, work.cache())?;
    if Uses::all(&workspace, &sources, std::slice::from_ref(&export))?[0].as_ref().is_some_and(|uses| !uses.numbers) {
        let compiled = native::one(&workspace, &work.roots, &export)?;
        println!("{}", answer(function, &compiled, args)?);
        return Ok(())
    }
    through_c(function, args, Program::new(&workspace, &sources, &[export])?)
}

fn count(function: &str, wants: &[&str], args: &[&str]) -> Result<(), String> {
    if wants.len() == args.len() { return Ok(()) }
    let wants = if wants.is_empty() { "no arguments".into() } else { wants.join(", then ") };
    Err(format!("{function} takes {wants}. You gave {}.", if args.is_empty() { "nothing".into() } else { args.join(" ") }))
}

fn wrong(function: &str, text: &str, wants: &str, i: usize, all: usize) -> String {
    format!("`{text}` is not {wants}, which {function} takes{}.", if all == 1 { String::new() } else { format!(" as argument {}", i + 1) })
}

/// The items of `[1, 2]`, or of `1,2`.
fn items(text: &str) -> impl Iterator<Item = &str> {
    let text = text.trim();
    let text = text.strip_prefix('[').and_then(|t| t.strip_suffix(']')).unwrap_or(text);
    text.split(',').filter(move |_| !text.trim().is_empty())
}

// ## Machine words

impl Type {
    fn wants(self) -> String {
        let below = |bits: u32| if bits < 64 { format!(" up to {}", (1u64 << bits) - 1) } else { String::new() };
        match self {
            Self::Bit => "true or false".into(),
            Self::Word(bits) => format!("a number{}", below(bits)),
            Self::Buffer(bits) => format!("a list such as 10,20,12{}", if bits < 64 { format!(", with numbers{}", below(bits)) } else { String::new() }),
        }
    }

    fn argument(self, text: &str) -> Option<Argument> {
        let word = |text: &str, bits: u32| text.trim().parse::<u64>().ok().filter(|n| bits == 64 || n >> bits == 0);
        Some(match self {
            Self::Bit => Argument::Word(match text { "true" => 1, "false" => 0, _ => return None }),
            Self::Word(bits) => Argument::Word(word(text, bits)?),
            Self::Buffer(bits) => {
                let items = items(text).map(|item| word(item, bits)).collect::<Option<Vec<_>>>()?;
                let bytes = items.iter().flat_map(|n| n.to_le_bytes()[..bits as usize / 8].to_vec()).collect();
                Argument::Array { bytes, length: items.len() }
            }
        })
    }

    /// What the next registers of the result stand for.
    fn show(self, words: &mut impl Iterator<Item = u64>, answer: &Answer) -> Option<String> {
        let word = words.next()?;
        Some(match self {
            Self::Bit => (word & 1 == 1).to_string(),
            // The rest of the register can be anything.
            Self::Word(bits) => (word & u64::MAX >> (64 - bits)).to_string(),
            Self::Buffer(bits) => {
                let items = answer.array(word, words.next()?, bits as usize / 8)?;
                format!("[{}]", items.iter().map(u64::to_string).collect::<Vec<_>>().join(", "))
            }
        })
    }
}

/// Call the function, and write the result as Heather would.
fn answer(function: &str, compiled: &Compiled<'_>, args: &[&str]) -> Result<String, String> {
    if let Some(proof) = compiled.params.iter().find(|p| p.passed.is_empty()) {
        return Err(format!("{function} needs a proof, `{}`, and the command line has no way to give one.\nWrite a function that takes the other arguments and calls it.", proof.text))
    }
    let types: Vec<_> = compiled.params.iter().flat_map(|p| &p.passed).collect();
    let wants: Vec<_> = types.iter().map(|t| t.wants()).collect();
    count(function, &wants.iter().map(String::as_str).collect::<Vec<_>>(), args)?;
    let passed = types.iter().zip(args).enumerate()
        .map(|(i, (ty, text))| ty.argument(text).ok_or_else(|| wrong(function, text, &wants[i], i, args.len())))
        .collect::<Result<Vec<_>, _>>()?;
    let answer = start::call(&compiled.code, &passed).map_err(|e| format!("cannot run {function}: {e}"))?;
    let (way, mut words) = answer.words(compiled.ways.len());
    let shown = compiled.ways.get(way).and_then(|(name, types)| {
        let values = types.iter().map(|ty| ty.show(&mut words, &answer)).collect::<Option<Vec<_>>>()?;
        Some(match (&name[..], &values[..]) {
            ("", [value]) => value.clone(),
            (name, []) if !name.is_empty() => name.to_owned(),
            _ => format!("{name}({})", values.join(", ")),
        })
    });
    shown.ok_or_else(|| format!("cannot run {function}: its answer makes no sense, which is a mistake in Heather"))
}

// ## `Nat`, by way of C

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
            let items = items(text).map(number).collect::<Option<Vec<_>>>()?;
            if items.is_empty() { return Some((String::new(), "NULL, 0".into())) }
            Some((format!("    static const uint64_t x{i}[] = {{{}}};\n", items.join(", ")), format!("x{i}, {}", items.len())))
        }
        AbiType::Value => None,
    }
}

fn through_c(function: &str, args: &[&str], program: Program) -> Result<(), String> {
    let (params, result) = (&program.functions[0].params, program.functions[0].result);
    count(function, &params.iter().map(|ty| kind(*ty)).collect::<Vec<_>>(), args)?;
    let (mut declared, mut passed) = (String::new(), vec!["&arena".to_owned()]);
    for (i, (&ty, text)) in params.iter().zip(args).enumerate() {
        let (declaration, value) = argument(i, ty, text).ok_or_else(|| wrong(function, text, kind(ty), i, args.len()))?;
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
    eprintln!("{function} works with Nat, so it went through C, and nothing is proved about the answer.");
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
