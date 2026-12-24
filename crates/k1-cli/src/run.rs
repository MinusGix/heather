//! `heather run` compiles one function, calls it and prints the answer.
mod start;

use super::{Workspace, build::{Export, native::{self, Made, Type}}, project};
use start::{Answer, Argument};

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
    let made = native::make(&workspace, &work.roots, std::slice::from_ref(&export), false, false)?;
    println!("{}", answer(function, &made, args)?);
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
fn answer(function: &str, made: &Made<'_>, args: &[&str]) -> Result<String, String> {
    let compiled = &made.functions[0];
    if let Some(p) = compiled.params.iter().find(|p| !p.sure) {
        let what = if p.passed.is_empty() { format!("a proof, `{}`", p.text) } else { format!("`{}`, which has a proof in it", p.text) };
        return Err(format!("{function} needs {what}. The command line has no way to give one, and the code can't test it.\nWrite a function that takes the other arguments and calls it."))
    }
    let types: Vec<_> = compiled.params.iter().flat_map(|p| &p.passed).collect();
    let wants: Vec<_> = types.iter().map(|t| t.wants()).collect();
    count(function, &wants.iter().map(String::as_str).collect::<Vec<_>>(), args)?;
    let passed = types.iter().zip(args).enumerate()
        .map(|(i, (ty, text))| ty.argument(text).ok_or_else(|| wrong(function, text, &wants[i], i, args.len())))
        .collect::<Result<Vec<_>, _>>()?;
    let answer = start::call(&made.code, compiled.answer.start, &passed).map_err(|e| format!("cannot run {function}: {e}"))?;
    let Some(answer) = answer else {
        let tested: Vec<_> = compiled.params.iter().filter(|p| p.passed.is_empty()).map(|p| format!("`{}`", p.text)).collect();
        return Err(format!("{function} stopped, because {} not hold for these arguments.", match &tested[..] { [one] => format!("{one} does"), all => format!("one of {} does", all.join(", ")) }))
    };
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
