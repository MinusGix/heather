//! `heather run` starts the program that a file has, or compiles one function, calls it and prints the answer.
pub(super) mod start;

use super::{Workspace, build::{Export, main_of, native::{self, Argument, Compiled, Proofs, Type, program}}, project};
use heather_k1_modules::files::label;
use start::Answer;
use std::{fs, path::PathBuf};

/// Start the program of a file, or of this project. It has this terminal, and its status is ours.
pub fn program(file: Option<&str>) -> Result<(), String> {
    let (work, file) = match file {
        Some(file) => {
            let paths = super::Args::parse(&[file], &[], &[])?;
            (project::work(&paths)?.pop().ok_or("expected one file")?, PathBuf::from(file))
        }
        None => {
            let project = project::current().map_err(|e| if e == project::NO_PROJECT { format!("{e}\nTo run a file that is in no project, name it: `heather run file.hthr`.") } else { e })?;
            let (roots, file) = (project.roots()?, project.src().join("main.hthr"));
            (project::Work { project: Some(project), roots, files: vec![] }, file)
        }
    };
    let main = main_of(&file);
    let source = fs::read_to_string(&file).map_err(|e| format!("{}: {e}", label(&file)))?;
    if !program::there(&source) {
        return Err((main.refuse)("this file has no `fn main`, so there is no program to start.\nTo call another function, name it, as in `heather run main::sum 10,20,12`"))
    }
    let made = program::make(&Workspace::new(None, work.cache())?, &work.roots, &main, false, program::Options::default())?;
    start::program(&made.file)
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
    let workspace = Workspace::new(None, work.cache())?;
    let call = |compiled: &Compiled<'_>| passed(function, compiled, args);
    let made = native::make(&workspace, &work.roots, std::slice::from_ref(&export), native::Wishes::default(), Some(&call))?;
    let answer = start::start(&made.program.expect("there are arguments")).map_err(|e| format!("cannot run {function}: {e}"))?;
    println!("{}", shown(function, &made.functions[0], answer)?);
    Ok(())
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
            Self::Bit => Argument::Bit(match text { "true" => true, "false" => false, _ => return None }),
            Self::Word(bits) => Argument::Word(word(text, bits)?),
            Self::Buffer(bits) => Argument::Buffer(items(text).map(|item| word(item, bits)).collect::<Option<_>>()?),
        })
    }

    /// What the next words of the result stand for.
    fn show(self, words: &mut impl Iterator<Item = u64>, answer: &Answer) -> Option<String> {
        let word = words.next()?;
        Some(match self {
            Self::Bit => (word & 1 == 1).to_string(),
            // The rest of the word can be anything.
            Self::Word(bits) => (word & u64::MAX >> (64 - bits)).to_string(),
            Self::Buffer(bits) => {
                let items = answer.array(word, words.next()?, bits as usize / 8)?;
                format!("[{}]", items.iter().map(u64::to_string).collect::<Vec<_>>().join(", "))
            }
        })
    }
}

/// The registers that carry arguments. A buffer takes two.
const REGISTERS: usize = 6;

/// The arguments, as the function's type says.
fn passed(function: &str, compiled: &Compiled<'_>, args: &[&str]) -> Result<Vec<Argument>, String> {
    if let Some((p, why)) = compiled.params.iter().find_map(|p| match &p.proofs { Proofs::Assumed(why) => Some((p, why)), _ => None }) {
        let cannot = if p.passed.is_empty() { format!("{function} needs a proof, `{}`. The command line has no way to give one, and the code can't test it.", p.text) }
            else { format!("{function} takes `{}`, and the code can't test whether the arguments make one: {why}.", p.text) };
        return Err(format!("{cannot}\nWrite a function that takes the other arguments and calls it."))
    }
    let types: Vec<_> = compiled.params.iter().flat_map(|p| &p.passed).collect();
    let wants: Vec<_> = types.iter().map(|t| t.wants()).collect();
    count(function, &wants.iter().map(String::as_str).collect::<Vec<_>>(), args)?;
    let words: usize = types.iter().map(|t| t.words()).sum();
    if words > REGISTERS { return Err(format!("cannot run {function}: its arguments take {words} registers, and there are {REGISTERS}")) }
    types.iter().zip(args).enumerate()
        .map(|(i, (ty, text))| ty.argument(text).ok_or_else(|| wrong(function, text, &wants[i], i, args.len())))
        .collect()
}

/// The result, as Heather would write it.
fn shown(function: &str, compiled: &Compiled<'_>, answer: Option<Answer>) -> Result<String, String> {
    let Some(answer) = answer else {
        let tested: Vec<_> = compiled.params.iter().filter(|p| matches!(p.proofs, Proofs::Tested)).map(|p| format!("`{}`", p.text)).collect();
        return Err(format!("{function} stopped, because {} not hold for these arguments.", match &tested[..] { [one] => format!("{one} does"), all => format!("one of {} does", all.join(", ")) }))
    };
    let mut words = answer.words();
    // If there are several ways to return, the first word says which one it was.
    let way = if compiled.ways.len() == 1 { Some(0) } else { words.next().and_then(|n| usize::try_from(n).ok()) };
    let shown = way.and_then(|way| compiled.ways.get(way)).and_then(|(name, types)| {
        let values = types.iter().map(|ty| ty.show(&mut words, &answer)).collect::<Option<Vec<_>>>()?;
        Some(match (&name[..], &values[..]) {
            ("", [value]) => value.clone(),
            (name, []) if !name.is_empty() => name.to_owned(),
            _ => format!("{name}({})", values.join(", ")),
        })
    });
    shown.ok_or_else(|| format!("cannot run {function}: its answer makes no sense, which is a mistake in Heather"))
}
