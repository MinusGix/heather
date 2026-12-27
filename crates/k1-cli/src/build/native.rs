//! `heather build` with the compiler that is written in Heather. The kernel
//! runs that compiler, and nothing here has to be right for the proof: this
//! writes a Heather module that says what the file is, and the kernel checks
//! it. The C header is the one output that no proof is about.
pub(crate) mod program;
mod routines;
mod vectors;
mod with_memory;

use super::{*, report::Report};
use heather_k1::{Decl, Fuel};
use heather_k1_modules::{Client, Elaborated, Hash, Number, digest};
use heather_syntax_v2::{Ast, DeclId, Item, parse_file};
use heather_trace as trace;
use routines::{Choice, Stuck};
use std::{cell::{Cell, RefCell}, collections::BTreeSet, rc::Rc};

/// What the compiler assumes about the processor.
const TARGET: &str = "Compiling for x86-64 (x86-64-v1), which every 64-bit x86 processor since 2003 can run.";
/// What one proof by evaluation may take. The elaborator has the same limit.
pub(super) const STEPS: u64 = 100_000_000;
/// The module that questions are asked in, and that the proof is checked in. No
/// file of a project has a space in its name.
const QUESTIONS: &str = "the questions";

/// The modules that a proof is written with, and then those for an object file.
const LIBRARY: [&[&str]; 4] = [&["native", "native"], &["native", "forms"], &["native", "copies"], &["native", "machine", "names"]];
const OBJECT: [&[&str]; 7] = [&["native", "guard"], &["native", "object", "outcome"], &["native", "object", "placed"], &["native", "object", "exported"], &["native", "object", "guarded"], &["native", "executable", "runs"], &["native", "executable", "outcome"]];

/// What tells what the optimizer did, and which facts would have helped it.
const REPORT: &[&str] = &["native", "optimize", "report"];

/// A value that fits in a register, or a buffer of them.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Type { Bit, Word(u32), Buffer(u32) }

impl Type {
    fn written(self) -> String {
        match self {
            Self::Bit => "Native::Ty::bit".into(),
            Self::Word(bits) => format!("Native::Ty::word(Native::Width::w{bits})"),
            Self::Buffer(bits) => format!("Native::Ty::buffer(Native::Width::w{bits})"),
        }
    }
}

/// What `heather run` passes for a value.
pub(crate) enum Argument { Bit(bool), Word(u64), Buffer(Vec<u64>) }

impl Argument {
    fn written(&self) -> String {
        let word = |n: &u64| format!("BitVec::ofNat({n})");
        match self {
            Self::Bit(bit) => bit.to_string(),
            Self::Word(n) => word(n),
            Self::Buffer(items) => lines(items.chunks(32).map(|line| format!("[{}]", line.iter().map(word).collect::<Vec<_>>().join(", ")))),
        }
    }
}

/// What to call a function with, once its type is known.
pub(crate) type Call<'a> = &'a dyn Fn(&Compiled<'_>) -> Result<Vec<Argument>, String>;

/// A parameter in the source, and what a call passes for it. Proofs have nothing.
pub(crate) struct Param {
    name: String,
    pub text: String,
    pub passed: Vec<Type>,
    pub proofs: Proofs,
}

impl Param {
    /// What has to hold at a call.
    pub fn claim(&self) -> String {
        if self.passed.is_empty() { return self.text.clone() }
        let ty = self.text.split_once(": ").map_or(self.text.as_str(), |(_, ty)| ty);
        format!("what is passed for {} is of type {ty}", self.name)
    }
}

/// What stands behind the proofs that a parameter is or has inside. The caller gives none.
pub(crate) enum Proofs {
    /// There are none: whatever is passed is an argument.
    None,
    /// The code tests all that they say.
    Tested,
    /// Nothing, for this reason.
    Assumed(String),
}

/// A function that other files can call, with its place in the code.
pub(crate) struct Compiled<'a> {
    name: &'a str,
    /// What a question has to define before it, if it isn't in the source as it is compiled.
    before: String,
    /// And after it, if a build needs more about it.
    after: String,
    /// Its whole name, such as `main::sum`.
    path: String,
    /// The first line of its source.
    signature: String,
    pub params: Vec<Param>,
    /// The ways to return, each with the constructor's name if there are several.
    pub ways: Vec<(String, Vec<Type>)>,
    /// The number of its routine, which is the same for all native code of this function.
    number: Option<u64>,
    /// What the reader says about its loops.
    remarks: Vec<String>,
    /// The native code that it calls itself, by its place in [`Code::called`].
    calls: Vec<usize>,
    guard: Option<Guard>,
    /// Which of the routines for buffers tests its own, if they can be mixed up.
    separate: Option<usize>,
    answer: Answer,
}

/// The tests of a function's preconditions: which ones there are, the native code that they
/// call, and their routine.
struct Guard { tested: Vec<bool>, calls: Vec<usize> }

/// What the compiler says about a function.
#[derive(Default)]
struct Answer {
    /// The buffers that it changes. The first one has the number `FIRST_OWN`.
    wrote: Vec<u8>,
    /// The words of stack that the functions that it calls and the tests need, if that is
    /// always the same.
    below: Option<u64>,
    /// The words of stack for itself.
    own: u64,
}

/// What a build should do besides code: keep the proof, say what the optimizer did, and leave out the
/// rule of a name, to see what it brings.
#[derive(Clone, Copy, Default)]
pub(crate) struct Wishes<'a> { pub keep_proof: bool, pub report: bool, pub without: Option<&'a str> }

impl Wishes<'_> {
    /// What to ask for an object file with these functions.
    fn questions(self, roots: &files::Roots, exports: &[Export<'_>], choice: &Choice) -> Result<Questions, String> {
        let library: Vec<_> = OBJECT.iter().chain(self.report.then_some(&REPORT)).copied().collect();
        Questions::new(roots, exports, self.keep_proof, &library, self.without, choice, &Rc::default())
    }
}

/// What the optimizer may use, without the rule of this name.
fn rules(without: Option<&str>) -> String {
    let (but, all) = match without {
        Some(name) => (format!(" but `{name}`"), format!("Native::Optimize::rules_without({}, by rules)", short_literal(name))),
        None => (String::new(), "by rules".into()),
    };
    format!("    // What the optimizer may use: every `rule theorem` in scope{but}.\n    fn rules → Native::Optimize::Rules {{ {all} }}\n")
}

/// `first_own` in `lib/native/outside.hthr`: the number of a routine's first buffer.
const FIRST_OWN: u8 = 7;

/// Stands for the number of a `main` that is asked about, which is no constant of a module.
const MAIN: u32 = u32::MAX;

/// Registered native code, by the number and the name of its constant, with what it calls.
struct Called {
    id: u32,
    name: String,
    /// The function that it is the code of.
    of: String,
    number: Option<u64>,
    calls: Vec<usize>,
    /// Whether it calls a routine that the compiler doesn't make. That is no part of the program.
    leaves: bool,
    /// Whether it calls the routine through its second entrance (lib/native/entrance.hthr).
    enters: bool,
}

impl Called {
    fn part(&self) -> String { format!("Native::part({})", self.name) }
}

/// The function that a report is about, and the names of its parameters, for the compiler and
/// from the source.
struct About<'a> { path: &'a str, part: &'a str, names: &'a str, params: &'a [&'a str] }

/// A routine, with its code as soon as the compiler has made it.
#[derive(Default)]
struct Routine {
    /// What a debugger shows.
    name: String,
    /// How Heather writes it.
    part: String,
    /// What it is, for someone who reads the proof.
    about: String,
    number: Option<u64>,
    /// The native code that it calls, by its place in [`Code::called`].
    calls: Vec<usize>,
    /// The export that needs it first, and what its refusal says before the reason.
    of: usize,
    trouble: &'static str,
    /// Whether it has to see the tables of the whole program, and not only its own.
    whole: bool,
    /// Whether it only tests something for another one.
    guard: bool,
    /// What the kernel needed to compile it, of [`STEPS`].
    steps: u64,
    /// Where it starts, and how many bytes before that are left out, so that no short loop is in two lines of 64 bytes.
    start: usize,
    unused: usize,
    good_starts: Vec<u8>,
    /// The buffers that it changes, and for each way to return the ones that come back, if it
    /// ever returns this way.
    wrote: Vec<u8>,
    back: Vec<Option<Vec<Maybe>>>,
    /// The pairs of buffers that callers may not mix up, and how many words their test takes.
    pairs: Vec<u8>,
    /// The words of stack for itself.
    slots: u64,
    /// The routines that it calls and that the compiler doesn't make, and where the code says how
    /// far something outside of it is. See [`Code::link`].
    leaves: Vec<u8>,
    tables: Vec<Vec<u8>>,
    references: Vec<usize>,
    code: Vec<u8>,
    /// Whether the compiler is done with it.
    made: bool,
}

/// Where a routine is while it is compiled by itself (`Native::alone`), and where the first one that it
/// calls is. The next one is `APART` further.
const ALONE: u32 = 1 << 29;
const CALLED: u32 = 1 << 28;
const APART: u32 = 16;

/// What is known of a buffer that comes back: it is one of the first ones, and can have bytes
/// in common with the second ones.
struct Maybe { near: Vec<u8>, twins: Vec<u8> }

const CALLS: &str = "it calls a function without machine code: ";

/// All that goes in one file.
#[derive(Default)]
struct Code {
    called: Vec<Called>,
    /// The tables of constants that they use, which are before them in the file.
    tables: Vec<u8>,
    /// After the tables: the routines whose code the compiler doesn't make, such as `copy`, by
    /// their number, and how long each is.
    given: Vec<(u8, usize)>,
    /// Then the size of all entrances.
    entrances: usize,
    /// Each one once, in the order of the file.
    routines: Vec<Routine>,
}

/// What the kernel is asked about: the files of some functions, and the
/// compiler in the library.
struct Questions {
    files: Vec<files::Source>,
    /// The module of each function.
    modules: Vec<String>,
    /// The one that somebody wrote, if the program is compiled with another vector.
    written: Option<String>,
    /// Whether the text with the other vector is no program.
    refused: Rc<Cell<bool>>,
    /// The modules that got a name here, and what their files are called.
    unnamed: Vec<(String, String)>,
    /// The imports that a question starts with.
    head: String,
    /// What each question and the proof declare first, once it is known: the functions in the compiler's language.
    natives: RefCell<String>,
    /// The rules that the optimizer may use.
    rules: String,
    /// What the compiler is made of, with what these import.
    compiler: Vec<String>,
    /// The whole names of what is compiled.
    exports: Vec<String>,
    /// The functions that this build made routines, which are in a module of their own.
    choice: Choice,
    /// Whether all files are right.
    opened: Cell<bool>,
    /// Why there is no code, if another routine could help.
    stuck: RefCell<Option<Stuck>>,
    /// The generic functions of the program, with the types that they are called with.
    given: RefCell<BTreeSet<String>>,
    /// Whether this program gets a memory. See [Self::better].
    has_memory: Cell<bool>,
    /// Whether `main` can be a routine that the start of the program calls. A list of arguments can't be passed.
    main_fits: Cell<bool>,
}

/// Whether a module can be named in an `import`. A file called `by` or `a b` can't.
fn importable(name: &str) -> bool { name.split("::").all(valid) && parse_file(&format!("import {name};")).errors.is_empty() }

impl Questions {
    fn new(roots: &files::Roots, exports: &[Export<'_>], keep_proof: bool, more: &[&[&str]], without: Option<&str>, choice: &Choice, refused: &Rc<Cell<bool>>) -> Result<Self, String> {
        let library = || LIBRARY.iter().chain(more);
        let modules = library()
            .map(|module| roots.locate(module).ok_or_else(|| format!("there is no module `{}`{}", module.join("::"), roots.no_module(module))))
            .collect::<Result<Vec<_>, _>>()?;
        let mut entries: Vec<&Path> = exports.iter().map(|e| e.entry.as_path()).collect();
        entries.sort();
        entries.dedup();
        let own = entries.len();
        entries.extend(modules.iter().map(PathBuf::as_path));
        let mut files = files::discover_all(&entries, roots.clone())?;
        // The proof imports these, so each needs a name that can be written. A file
        // outside the import root has none, and nothing else imports it.
        let (mut own_names, mut unnamed) = (Vec::new(), Vec::new());
        for entry in &entries[..own] {
            let path = entry.canonicalize().map_err(|e| format!("{}: {e}", entry.display()))?;
            let at = files.iter().position(|f| f.path == path).ok_or("expected entry file")?;
            if !importable(&files[at].name) {
                let name = format!("file{at}");
                if files.iter().any(|f| f.name == name) { return Err(format!("{}: rename this file, so that a module can import it", entry.display())) }
                if keep_proof { return Err(format!("{}: with --proof, the proof has to import this file, so it needs a name that `import` takes, inside the import root", entry.display())) }
                unnamed.push((name.clone(), path.file_stem().unwrap_or_default().to_string_lossy().into_owned()));
                files[at].name = name;
            }
            own_names.push((path, files[at].name.clone()));
        }
        let module = |entry: &Path| -> Result<String, String> {
            let path = entry.canonicalize().map_err(|e| format!("{}: {e}", entry.display()))?;
            Ok(own_names.iter().find(|f| f.0 == path).ok_or("expected entry file")?.1.clone())
        };
        let mut modules = exports.iter().map(|e| module(&e.entry)).collect::<Result<Vec<_>, _>>()?;
        let mut written = None;
        if more.contains(&vectors::MORE[0]) && !refused.get() && let Some(copy) = vectors::copy(&mut files, &modules[0], exports[0].name) {
            own_names.push((PathBuf::new(), copy.clone()));
            written = Some(std::mem::replace(&mut modules[0], copy));
        }
        let compiler: Vec<_> = library().map(|m| m.join("::")).collect();
        let mut imports = compiler.clone();
        for (_, name) in own_names { if !imports.contains(&name) { imports.push(name) } }
        // A file with `register native` can have code that these functions call, and
        // the optimizer uses each `rule theorem`.
        for f in &files { if ["register native", "rule theorem"].iter().any(|s| f.text.contains(s)) && importable(&f.name) && !imports.contains(&f.name) { imports.push(f.name.clone()) } }
        if !choice.chosen.is_empty() {
            for unit in routines::units(&files, &choice.chosen) {
                imports.push(unit.name.clone());
                files.push(unit);
            }
        }
        let guards = more.contains(&OBJECT[0]);
        let head = format!("import native::native::{{ Native }};\n{}{}", if guards { "import native::guard::{ Guard };\n" } else { "" }, imports.iter().map(|m| format!("import {m};\n")).collect::<String>());
        imports.splice(0..0, [&["native::native"][..], if guards { &["native::guard"] } else { &[] }].concat().iter().map(|name| (*name).to_owned()));
        files.push(files::Source { path: QUESTIONS.into(), text: head.clone(), name: QUESTIONS.into(), imports, library: false, refused: vec![] });
        let exports = modules.iter().zip(exports).map(|(module, e)| format!("{module}::{}", e.name)).collect();
        Ok(Self { files, modules, written, refused: refused.clone(), unnamed, head, natives: RefCell::default(), rules: rules(without), compiler, exports, choice: choice.clone(), has_memory: Cell::new(false), main_fits: Cell::new(false), opened: Cell::new(false), stuck: RefCell::new(None), given: RefCell::default() })
    }

    /// The name of a declaration as someone knows it who wrote its file.
    fn known(&self, name: &str) -> String {
        let name = vectors::written(name);
        let of_file = |(module, file): &(String, String)| Some(format!("{file}{}", name.strip_prefix(module.as_str()).filter(|rest| rest.starts_with("::"))?));
        self.unnamed.iter().find_map(of_file).unwrap_or_else(|| name.to_owned())
    }

    /// All that the result depends on: the texts, what is asked of them, and this program itself.
    fn identity(&self, exports: &[Export<'_>], wanted: &str) -> Option<Hash> {
        let own = std::env::current_exe().and_then(fs::metadata).ok()?;
        let since = own.modified().ok()?.duration_since(std::time::UNIX_EPOCH).ok()?;
        let mut all = format!("{wanted}\0{}\0{since:?}\0{}\0{}\0{:?}\0{:?}", own.len(), self.head, self.rules, self.modules, exports.iter().map(|e| e.name).collect::<Vec<_>>()).into_bytes();
        for (file, text) in self.files.iter().zip(heather_k1_modules::map(&self.files, |f| digest(f.text.as_bytes()))) {
            all.extend(file.name.as_bytes());
            all.push(0);
            all.extend(text);
        }
        Some(digest(&all))
    }

    /// Ask with the compiler and the functions at hand. Returns `Ok(Err(failed_units))` if
    /// `workspace.open` failed exclusively on generated `chosen_routines::u_*` unit modules.
    fn ask_checked<T>(&self, workspace: &Workspace, answer: impl FnOnce(&Client<'_>) -> io::Result<T>) -> Result<Result<T, Vec<String>>, String> {
        // Most of these files are the proof that the compiler is right.
        if heather_k1_modules::unchecked(workspace.caches(), &self.files) > 100 {
            eprintln!("Checking the compiler, which is a part of the library, before its first use. This takes a minute or more, once.");
        }
        // The program ends soon after this, and taking all terms apart takes a while.
        let opening = trace::phase("open the library");
        let built = match workspace.open_checked(&self.files) {
            Ok(Ok(built)) => built,
            Ok(Err(found)) => {
                self.refused.set(self.written.is_some() && self.choice.chosen.is_empty());
                if !self.choice.chosen.is_empty() {
                    let failed: Vec<String> = found.failed_files().into_iter().map(str::to_owned).collect();
                    if !failed.is_empty() && failed.iter().all(|f| f.starts_with(routines::UNIT_PREFIX)) {
                        return Ok(Err(failed));
                    }
                }
                return Err(found.without(QUESTIONS).report());
            }
            Err(text) => {
                self.refused.set(self.written.is_some() && self.choice.chosen.is_empty());
                return Err(text);
            }
        };
        drop(opening);
        self.opened.set(true);
        // The proof would be worth as much as the axiom.
        for file in &self.files {
            if let Some(name) = built.declared.get(&file.name).and_then(|d| d.axioms.first()) {
                return Err(format!("{} has the axiom `{name}`, and code whose proof may rest on one is never made.\nProve it, or move the function to a file that doesn't import this one", files::label(&file.path)))
            }
            let kernel_axioms = built.modules.get(&file.name).map_or_else(
                || built.declared.get(&file.name).map_or(0, |d| d.kernel_axioms),
                |seg| seg.kernel_axioms(),
            );
            if kernel_axioms > 0 {
                return Err(format!("{} has {kernel_axioms} kernel axiom(s), and code whose proof may rest on one is never made", files::label(&file.path)))
            }
        }
        built.with_client(QUESTIONS, answer).map(Ok).map_err(|e| e.to_string())
    }

    /// A proof that needs no virtual modules of this build: all chosen routines are inlined into
    /// a single `namespace chosen_routines { ... }` block, and any extra defining/type modules are imported.
    fn alone(&self, mut proof: String) -> String {
        if self.choice.chosen.is_empty() { return proof }
        let mut extra_imports = String::new();
        for c in &self.choice.chosen {
            for m in std::iter::once(&c.module).chain(&c.type_modules) {
                if !m.is_empty() && importable(m) {
                    let line = format!("import {m};\n");
                    if !proof.contains(&line) && !extra_imports.contains(&line) {
                        extra_imports += &line;
                    }
                }
            }
        }
        let chosen = format!("{extra_imports}\n// These functions have routines of their own, since all in one would be too much for a proof, or they call themselves.\nnamespace {} {{\n{}}}\n", routines::MODULE, routines::declarations(&self.choice.chosen));
        let mut inserted = false;
        for c in &self.choice.chosen {
            let unit = routines::unit_module(&c.path);
            let imp = format!("import {unit};\n");
            if !inserted {
                if proof.contains(&imp) {
                    proof = proof.replacen(&imp, &chosen, 1);
                    inserted = true;
                }
            } else {
                proof = proof.replace(&imp, "");
            }
            proof = proof.replace(&format!("{unit}::"), &format!("{}::", routines::MODULE));
        }
        proof
    }

    /// What the reader says if there is no code. If a function calls itself, a routine helps, and if reading takes too
    /// much, one for a part of it does.
    fn unread(&self, client: &Client<'_>, module: &str, before: &str, path: &str, why: String) -> String {
        let name = why.split_once("can't make code for `").and_then(|(_, rest)| rest.split_once("`: this function calls itself"));
        let stuck = match name {
            Some((name, _)) => Some(Stuck::CallsItself(name.to_owned(), module.to_owned())),
            // The function that Linux starts isn't one of the source.
            None if why.contains("exceeded its limit (fuel)") => Some(Stuck::TooLarge(self.exports.iter().find(|e| *e == path).unwrap_or(&self.exports[0]).clone())),
            None => None,
        };
        if stuck.is_some() {
            *self.stuck.borrow_mut() = stuck;
            if let Ok(trial) = ask(client, "find the types of its calls", &self.question(&format!("{before}    fn types → {path} = {path} {{ Refl() }}\n"))) { self.learn(&trial, trial.len() - 1) }
        }
        why
    }

    /// How many steps the kernel may take to compile it.
    fn most_of(&self, code: &Code, routine: &Routine) -> u64 { if routine.guard { STEPS } else { self.most(&self.whose(code, routine)) } }

    /// The function that this is the routine of.
    fn whose(&self, code: &Code, routine: &Routine) -> String {
        code.called.iter().find(|c| c.part() == routine.part).map_or_else(|| self.exports[routine.of].clone(), |c| c.of.clone())
    }

    /// Find out with which types the function is run that declaration `i` is the code of.
    fn learn(&self, trial: &Elaborated<'_>, i: usize) {
        let own = routines::modules(self);
        self.given.borrow_mut().extend(trial.given_types(i, &|module| own.contains(module)));
    }

    /// This routine is too much for one proof.
    fn too_large(&self, code: &Code, routine: &Routine) { *self.stuck.borrow_mut() = Some(Stuck::TooLarge(self.whose(code, routine))); }

    /// The signature and the parameters of a function, as its file has them.
    fn source(&self, export: &Export<'_>, module: &str) -> io::Result<(String, Vec<(String, String)>)> {
        let refuse = |why: &str| refusal(export, why);
        let file = self.files.iter().find(|f| f.name == *module).unwrap();
        let ast = parse_file(&file.text);
        let Some(id) = function(&ast, export.name) else {
            let near = files::nearest(export.name, ast.symbols.iter().copied().filter(|name| function(&ast, name).is_some()));
            let hint = near.map_or(String::new(), |near| format!("\nDid you mean `{}{near}`?", export.prefix));
            return Err(refuse(&format!("{} has no `fn` of this name, and only a function has code{hint}", files::label(&file.path))))
        };
        Ok(source_of(&file.text, &ast, id))
    }

    /// Read a function, and find the native code that it calls.
    fn read<'a>(&self, client: &Client<'_>, export: &Export<'a>, module: &str, code: &mut Code) -> io::Result<Compiled<'a>> {
        let refuse = |why: &str| refusal(export, why);
        let path = format!("{module}::{}", export.name);
        let (signature, params) = self.source(export, module)?;
        if let Some((_, text)) = params.iter().find(|p| program::only_here(&p.1, &params)) {
            return Err(refuse(&format!("only a program can lend it `{text}`. `fn main` becomes a program: `heather run main.hthr` starts it")))
        }
        let mentions_nat = params.iter().map(|p| p.1.as_str()).chain(signature.rsplit(')').next()).any(|text| text.split(|c: char| !c.is_alphanumeric()).any(|word| word == "Nat"));
        let advice = if mentions_nat { "\nA `Nat` can be larger than any register. Use a word, such as `u64`" } else { "" };
        // The module can have a name that nobody wrote.
        let said = |e: io::Error| e.to_string().replace(&format!("{module}::"), "");
        let term = asked(&path, &signature);
        let mut trial = ask(client, "read the function", &self.question(&format!("    fn code → Native({term}) {{ by read }}\n    fn guard → Guard(code) {{ by read }}\n"))).map_err(|e| refuse(&(self.unread(client, module, "", &term, said(e)) + advice)))?;
        // issues/native-reader-long-functions.md
        if trial.body(0).is_some_and(|body| wire::encode(&[Decl::Def { univ_params: 0, ty: Node::Nat.expr(), body: body.clone(), reducible: true }]).is_err()) {
            return Err(refuse("it is too long: what the reader makes of it is nested more deeply than a proof may be.\nSplit the function into shorter ones"))
        }
        if trial.body(0).is_some_and(|body| takes_blocks(&trial, body)) { return Err(refuse(NO_HEAP)) }
        let odd = || refuse("the reader's answer isn't code");
        self.learn(&trial, 0);
        let (calls, remarks) = (code.callees(&mut trial, 0, NEEDS).ok_or_else(odd)?, trial.remarks());
        let number = trial.body(0).and_then(number);
        let (tested, open) = trial.body(1).and_then(|guard| Some((bits(&trial, guard, TESTED)?, bits(&trial, guard, OPEN)?))).ok_or_else(odd)?;
        let guard = if tested.contains(&true) { Some(Guard { tested: tested.clone(), calls: code.callees(&mut trial, 1, GUARD_NEEDS).ok_or_else(odd)? }) } else { None };
        let shape = trial.body(0).and_then(|body| shape(&trial, body)).filter(|shape| shape.passed.len() == params.len())
            .ok_or_else(|| refuse("it isn't clear what a call passes"))?;
        // What isn't passed is a precondition, and that speaks of what is.
        if let Some((_, text)) = params.iter().zip(&shape.passed).find_map(|(p, how)| matches!(how, Passed::Nothing { closed: true }).then_some(p)) {
            return Err(refuse(&format!("a call can't pass `{text}`, and it says nothing about the other arguments{advice}")))
        }
        let (mut tested, mut open) = (tested.into_iter(), open.into_iter());
        let mut params = params.into_iter().zip(shape.passed).map(|((name, text), passed)| {
            let (passed, open) = match passed { Passed::These(types) => (types, open.next() == Some(true)), Passed::Nothing { .. } => (vec![], false) };
            let proofs = if tested.next() == Some(true) { Proofs::Tested } else if open { Proofs::None } else { Proofs::Assumed(String::new()) };
            Param { name, text, passed, proofs }
        }).collect::<Vec<_>>();
        let names: String = params.iter().enumerate().map(|(i, p)| if p.name == "_" { format!(", arg{}", i + 1) } else { format!(", {}", p.name) }).collect();
        for (i, p) in params.iter_mut().enumerate() {
            let Proofs::Assumed(reason) = &mut p.proofs else { continue };
            let why = ask(client, "read a precondition", &self.question(&format!("    fn code → Native({term}) {{ by read }}\n    fn guard → Guard(code) {{ by read({i}{names}) }}\n"))).err();
            if let Some(e) = why { let e = said(e); *reason = e.rsplit_once("error: ").map_or(e.as_str(), |(_, why)| why).lines().next().unwrap_or_default().to_owned(); }
        }
        Ok(Compiled { name: short(export.name), before: String::new(), after: String::new(), path, signature, params, ways: shape.ways, number, remarks, calls, guard, separate: None, answer: Answer::default() })
    }

    /// The source of a question.
    fn question(&self, declarations: &str) -> String { format!("{}namespace Proof {{\n{}{declarations}}}\n", self.head, self.natives.borrow()) }

    /// Read these functions for good. No later question reads them again.
    fn begin<'c>(&self, client: &'c Client<'_>, natives: String) -> io::Result<Elaborated<'c>> {
        *self.natives.borrow_mut() = natives;
        let _phase = trace::phase_of("question", "read the functions");
        let read = client.begin(&self.question(""));
        if read.is_err() { self.natives.borrow_mut().clear(); }
        read
    }

    /// What the optimizer says about the exported functions, and then about those that they call.
    fn reports(&self, client: &Client<'_>, functions: &[Compiled<'_>], code: &Code) -> Vec<Result<Report, String>> {
        let mut all: Vec<_> = functions.iter().map(|f| {
            let params: Vec<_> = f.params.iter().map(|p| p.name.as_str()).collect();
            self.report(client, code, About { path: &f.path, part: &f.part(), names: &f.value_names(), params: &params }).map(|mut report| { report.remarks.clone_from(&f.remarks); report })
        }).collect();
        // Nobody asked for the names of these parameters. The source has them where a place is found.
        for c in &code.called { if !functions.iter().any(|f| f.path == c.of) { all.push(self.report(client, code, About { path: &c.of, part: &c.part(), names: "[]", params: &[] }).map(|mut r| {
            r.routine = self.choice.chosen.iter().find(|f| f.path == c.of).map(|f| f.why.clone());
            if c.of.contains('<') { r.name = routines::shown(&c.of) }
            r
        })) } }
        all
    }

    fn report(&self, client: &Client<'_>, code: &Code, about: About<'_>) -> Result<Report, String> {
        let About { path, part, names, params } = about;
        let question = format!("{rules}    fn report → Nat {{ Native::answer(Native::Optimize::Report::everything(rules, {names}, {part})) }}\n", rules = self.rules);
        let said = ask(client, "say what the optimizer did", &self.question(&question)).map_err(|e| e.to_string()).and_then(|mut trial| { let last = trial.len() - 1; Ok(text_within(&mut trial, last, 4 * STEPS)?.0) });
        let source = self.files.iter().find_map(|file| Some((file, path.strip_prefix(&file.name)?.strip_prefix("::")?)));
        let source = source.and_then(|(file, name)| {
            let ast = parse_file(&file.text);
            let id = function(&ast, name)?;
            let Item::Fn(_, _, body) = ast[id].kind.item else { return None };
            let names: Vec<_> = source_of(&file.text, &ast, id).1.into_iter().map(|p| p.0).collect();
            Some((file, ast[body].span, names, ast))
        });
        let find = |shown: &str, count: usize| {
            let (file, body, names, ast) = source.as_ref()?;
            let found = place::find(ast, *body, place::Params { source: names, used: params, count }, shown)?;
            let at = found.span.map(|span| {
                let (line, column) = files::position(&file.text, span.start as usize);
                (report::Place { file: files::label(&file.path), line, column }, file.text[span.start as usize..span.end as usize].to_owned())
            });
            Some(report::Found { at, names: found.names })
        };
        let steps = code.routines.iter().find(|r| r.part == part).map_or(0, |r| r.steps);
        // A file outside the import root has a name that only the questions use.
        let path = if self.unnamed.iter().any(|u| path.strip_prefix(&u.0).is_some_and(|rest| rest.starts_with("::"))) { short(path) } else { path };
        said.and_then(|said| Report::read(path, steps, &String::from_utf8_lossy(&said), find).ok_or_else(|| "it gave no answer".into()))
            .map_err(|why| format!("{path}: can't say what the optimizer did: {why}"))
    }

    /// Let the kernel compile some routines, and put them at the end. Each is compiled by itself, with
    /// what is known of those that it calls. So all whose calls are compiled go at once.
    fn compile(&self, client: &Client<'_>, exports: &[Export<'_>], code: &mut Code, routines: Vec<Routine>) -> io::Result<()> {
        let new = code.routines.len()..code.routines.len() + routines.len();
        code.routines.extend(routines);
        loop {
            let ready: Vec<usize> = new.clone().filter(|&k| {
                let r = &code.routines[k];
                !r.made && r.calls.iter().all(|&c| code.called(c).is_none_or(|c| c.made))
            }).collect();
            if ready.is_empty() { break }
            self.compile_these(client, exports, code, &ready)?;
        }
        for k in new {
            if !code.routines[k].made { return Err(refusal(&exports[code.routines[k].of], "the compiler gave no answer")) }
            let lost = || io::Error::other("the compiler gave no answer about what a routine refers to");
            if !code.link(k).ok_or_else(lost)? {
                (code.routines[k].whole, code.routines[k].made) = (true, false);
                self.compile_these(client, exports, code, &[k])?;
                if !code.link(k).ok_or_else(lost)? { return Err(lost()) }
            }
        }
        Ok(())
    }

    fn compile_these(&self, client: &Client<'_>, exports: &[Export<'_>], code: &mut Code, these: &[usize]) -> io::Result<()> {
        let routines: Vec<_> = these.iter().map(|&k| &code.routines[k]).collect();
        let mut declarations = format!("{}{}", self.rules, code.front());
        for (i, r) in routines.iter().enumerate() {
            // Include depth-2 callees after direct callees so two-pass bottom-up inlining sees
            // the same `bodies2` in `Native::outcome` as in the whole-program `made_k` proof.
            // Direct callees stay at indices `0..` so `Code::link`'s `CALLED + i * APART` mapping is unchanged.
            let mut seen: Vec<usize> = r.calls.clone();
            for &c in &r.calls {
                if let Some(callee) = code.called(c) {
                    for &d in &callee.calls {
                        if !seen.contains(&d) && code.called(d).is_some_and(|cc| cc.part != r.part) {
                            seen.push(d);
                        }
                    }
                }
            }
            let before: Vec<_> = seen.iter().filter_map(|&c| code.called(c)).zip((CALLED..).step_by(APART as usize)).map(|(c, start)| c.written_at("Nil", 0, start as usize)).collect();
            // A question says no more than what the code depends on. Then its answer is still
            // known after other parts of the program have changed, and in other programs.
            let tables = if r.whole { "Some(tables)" } else { "None" };
            declarations += &format!("    fn outcome_{i} → Nat {{ Native::outcome(rules, {tables}, doors, [{}], {}, {}) }}\n", before.join(", "), r.guard, r.part);
        }
        let mut trial = ask(client, "compile a routine", &self.question(&declarations))?;
        let first = trial.len() - these.len();
        let most: Vec<_> = routines.iter().enumerate().map(|(i, r)| (first + i, self.most_of(code, r))).collect();
        let answers = trial.numbers(&most);
        for (&k, answer) in these.iter().zip(answers) {
            let routine = &code.routines[k];
            let refuse = |why: &str| refusal(&exports[routine.of], &format!("{}{why}", routine.trouble));
            let path = self.whose(code, routine);
            let (answer, steps) = bytes_of(answer).map_err(|e| {
                if e != too_long(THIS) { return refuse(&e) }
                *self.stuck.borrow_mut() = Some(if self.most_of(code, routine) < STEPS { Stuck::NoHelp } else { Stuck::TooLarge(path.clone()) });
                refuse(&too_long(&format!("`{}`", routine.name)))
            })?;
            if !routine.guard && let Some(stuck) = self.better(&path, steps) {
                *self.stuck.borrow_mut() = Some(stuck);
                return Err(refuse("another choice of its routines could be better"))
            }
            let routine = &mut code.routines[k];
            routine.steps = steps;
            match &answer[..] {
                [0, why @ ..] => return Err(refusal(&exports[routine.of], &format!("{}{}", routine.trouble, String::from_utf8_lossy(why)))),
                [1, rest @ ..] => routine.fill(rest),
                _ => None,
            }.ok_or_else(|| refusal(&exports[routine.of], "the compiler gave no answer"))?;
        }
        Ok(())
    }

    /// What comes before all routines. Its size has to be known before there is any code.
    fn front(&self, client: &Client<'_>, code: &mut Code, all: &[Routine]) -> io::Result<()> {
        let parts: Vec<_> = all.iter().map(|r| r.part.as_str()).collect();
        let mut trial = ask(client, "find the tables", &self.question(&format!("    fn front → Nat {{ Native::front_outcome([{}]) }}\n", parts.join(", "))))?;
        let last = trial.len() - 1;
        let answer = text(&mut trial, last).map_err(io::Error::other)?;
        let mut rest = &answer[..];
        let given = byte(&mut rest).and_then(|n| (0..n).map(|_| Some((byte(&mut rest)?, four_in(&mut rest)?))).collect::<Option<_>>());
        let (given, size) = given.zip(number_in(&mut rest)).ok_or_else(|| io::Error::other("the compiler gave no answer about the tables of constants"))?;
        (code.given, code.entrances, code.tables) = (given, size as usize, rest.to_vec());
        Ok(())
    }

    /// Compile the functions, the tests in front of them, and all that they call.
    fn compile_all<'a>(&self, client: &Client<'_>, exports: &[Export<'a>], functions: &[Compiled<'a>], code: &mut Code) -> io::Result<()> {
        let mut all: Vec<Routine> = Vec::new();
        for (of, f) in functions.iter().enumerate() {
            let (name, path) = (f.name, &f.path);
            code.add_called(&mut all, &f.calls, of, CALLS);
            if let Some(c) = code.registered(f) { code.add_called(&mut all, &[c], of, "") } else {
                all.push(Routine { name: path.clone(), part: f.part(), about: format!("The code of `{path}`."), number: f.number, calls: f.calls.clone(), of, ..Routine::default() })
            }
            if let Some(guard) = &f.guard {
                code.add_called(&mut all, &guard.calls, of, "its preconditions can't be tested: it calls a function without machine code: ");
                all.push(Routine {
                    name: format!("{path}::preconditions"), part: format!("Native::guard_part({name}::tests)"), about: format!("Tests the preconditions of `{path}`."), calls: guard.calls.clone(), of,
                    trouble: "its preconditions can't be tested: ", guard: true, ..Routine::default()
                })
            }
        }
        for r in &mut all { r.name = self.known(&r.name) }
        self.front(client, code, &all)?;
        self.compile(client, exports, code, all)
    }

    /// Compile the tests that the buffers of a call are separate. Functions with the same buffers share one.
    fn separate<'a>(&self, client: &Client<'_>, exports: &[Export<'a>], functions: &mut [Compiled<'a>], code: &mut Code) -> io::Result<()> {
        let (mut tests, mut tested) = (Vec::new(), Vec::new());
        for (of, f) in functions.iter_mut().enumerate() {
            let own = code.routine(f).ok_or_else(|| refusal(&exports[of], "the compiler gave no answer"))?;
            f.answer.wrote.clone_from(&own.wrote);
            f.answer.own = own.slots;
            if own.pairs.is_empty() { continue }
            let known = tested.iter().position(|pairs| *pairs == own.pairs);
            f.separate = known.or(Some(tested.len()));
            if known.is_some() { continue }
            let part = format!("Native::separate_part({}, {}, {}::native.routine)", tested.len(), own.facts(), f.name);
            tests.push(Routine { name: self.known(&format!("{}::separate", f.path)), part, about: format!("Tests that buffers are separate, for `{}` and others like it.", f.path), of, guard: true, ..Routine::default() });
            tested.push(own.pairs.clone());
        }
        self.compile(client, exports, code, tests)
    }
}

fn refusal(export: &Export<'_>, why: &str) -> io::Error { io::Error::other((export.refuse)(&format!("cannot compile {}: {why}", export.name))) }

/// A function in the compiler's language, and the tests of its preconditions.
fn natives(f: &Compiled<'_>, code: &Code) -> String {
    let Compiled { name, before, after, path, signature, .. } = f;
    let tests = if f.guard.is_some() { format!("    fn {name}::tests → Guard({name}::native) {{ by read }}\n\n") } else { String::new() };
    // What calls `main` for a program was written for it, and takes something.
    let path = if before.is_empty() { asked(path, signature) } else { path.clone() };
    native_of(name, before, &path, code.native(f)) + after + &tests
}

/// Whether a function is declared as `fn seven() → u8`, so that `seven()` is what it gives. `fn seven → u8` is
/// a value, and with parameters it is the function itself that is meant.
fn takes_brackets(source: &str) -> bool { source.split(['→', '{']).next().unwrap_or_default().split("->").next().unwrap_or_default().trim_end().ends_with("()") }

/// How the reader is asked about a function.
fn asked(path: &str, signature: &str) -> String { if takes_brackets(signature) { format!("{path}()") } else { path.to_owned() } }

fn native_of(name: &str, before: &str, path: &str, by: &str) -> String { format!("{before}    // `{path}` in the compiler's language.\n    fn {name}::native → Native({path}) {{ {by} }}\n\n") }

impl Routine {
    /// What others have to know of it, as the proof writes it.
    fn facts(&self) -> String {
        let one = |b: &Maybe| format!("Native::Maybe::mk({:?}, {:?})", b.near, b.twins);
        let back: Vec<_> = self.back.iter().map(|way| way.as_ref().map_or("None".into(), |all| format!("Some([{}])", all.iter().map(one).collect::<Vec<_>>().join(", ")))).collect();
        format!("Native::Facts::mk({:?}, [{}], {})", self.wrote, back.join(", "), self.slots)
    }
    /// The whole routine, as the proof writes it.
    fn written(&self, code: &str) -> String { self.written_at(code, self.unused, self.start) }
    fn written_at(&self, code: &str, unused: usize, start: usize) -> String { format!("Native::Placed::mk({}, {}, {}, {unused}, {start}, {}, {code})", short_literal(&self.name), self.part, self.guard, self.facts()) }

    /// Take apart what `Native::outcome` says after the first byte.
    fn fill(&mut self, mut bytes: &[u8]) -> Option<()> {
        self.wrote = listed(&mut bytes)?;
        self.back = (0..byte(&mut bytes)?).map(|_| {
            if byte(&mut bytes)? == 0 { return Some(None) }
            (0..byte(&mut bytes)?).map(|_| Some(Maybe { near: listed(&mut bytes)?, twins: listed(&mut bytes)? })).collect::<Option<_>>().map(Some)
        }).collect::<Option<_>>()?;
        self.pairs = listed(&mut bytes)?;
        self.slots = number_in(&mut bytes)?;
        self.good_starts = listed(&mut bytes)?;
        self.leaves = listed(&mut bytes)?;
        self.tables = (0..four_in(&mut bytes)?).map(|_| { let n = four_in(&mut bytes)?; Some(bytes.split_off(..n)?.to_vec()) }).collect::<Option<_>>()?;
        self.references = (0..four_in(&mut bytes)?).map(|_| four_in(&mut bytes)).collect::<Option<_>>()?;
        self.code = bytes.to_vec();
        self.made = true;
        Some(())
    }
}

fn byte(bytes: &mut &[u8]) -> Option<u8> { bytes.split_off_first().copied() }

fn listed(bytes: &mut &[u8]) -> Option<Vec<u8>> {
    let n = byte(bytes)?;
    Some(bytes.split_off(..n as usize)?.to_vec())
}

/// `bytes_until` of `native::machine::starts`: how many bytes to leave out so that a routine starts at one of these places in a line of 64.
fn bytes_until(good: &[u8], at: usize) -> usize { (0..64).find(|n| good.contains(&((at + n) as u8 % 64))).unwrap_or(0) }

fn four_in(bytes: &mut &[u8]) -> Option<usize> { Some(u32::from_le_bytes(bytes.split_off(..4)?.try_into().ok()?) as usize) }
fn number_in(bytes: &mut &[u8]) -> Option<u64> { Some(u64::from_le_bytes(bytes.split_off(..8)?.try_into().ok()?)) }

/// The routine of a function, whichever native code it was made from.
fn find<'a>(routines: &'a [Routine], part: &str, number: Option<u64>) -> Option<&'a Routine> {
    routines.iter().find(|r| r.part == part || number.is_some() && r.number == number)
}

impl Code {
    /// What comes after some tables starts at a multiple of 16.
    fn after_tables(tables: usize) -> usize { tables.next_multiple_of(16) }

    /// Put a routine behind the one before it, and let its code say how far the things outside of it
    /// are from there. Whether this is right is for the proof to say. False if it can't be said which
    /// table is meant: one can begin with another, and the two be apart in this program.
    fn link(&mut self, k: usize) -> Option<bool> {
        let sizes = |of: &[u8]| self.given.iter().filter(|g| of.contains(&g.0)).map(|g| g.1).sum::<usize>();
        let given = Self::after_tables(self.tables.len());
        let entrances = given + sizes(&self.given.iter().map(|g| g.0).collect::<Vec<_>>());
        let at = k.checked_sub(1).map_or(entrances + self.entrances, |last| self.routines[last].start + self.routines[last].code.len());
        let r = &self.routines[k];
        let unused = bytes_until(&r.good_starts, at);
        let start = at + unused;
        // By itself, it has only its own tables in front of it, and the routines that it calls. A
        // table that is somewhere in those before it isn't there twice. As `find_bytes` and `with_table`
        // of the compiler, each begins at a multiple of 16.
        let find = |all: &[u8], table: &[u8]| (0..=all.len()).step_by(16).find(|&at| all[at..].starts_with(table));
        let mut own: Vec<u8> = if r.whole { self.tables.clone() } else { vec![] };
        for table in &r.tables { if find(&own, table).is_none() { own.resize(own.len().next_multiple_of(16), 0); own.extend(table) } }
        let Some(mut moved) = r.tables.iter().map(|table| Some((find(&own, table)?, find(&self.tables, table)?))).collect::<Option<Vec<_>>>() else { return Some(false) };
        moved.sort_unstable();
        moved.dedup();
        if moved.windows(2).any(|two| two[0].0 == two[1].0) { return Some(false) }
        let own_given = Self::after_tables(own.len());
        let own_entrances = own_given + sizes(&r.leaves);
        let place = |call: bool, to: u32| Some(match to {
            // Only a call goes to a routine. All else is the address of a table.
            _ if !call => moved.iter().find(|m| m.0 == to as usize)?.1,
            ALONE => start,
            CALLED.. => {
                let c = r.calls.iter().filter_map(|&c| self.called(c)).nth(((to - CALLED) / APART) as usize)?;
                if !(to - CALLED).is_multiple_of(APART) { return None }
                c.start
            }
            _ if to as usize >= own_entrances => to as usize - own_entrances + entrances,
            _ => {
                let (mut own, mut there) = (own_given, given);
                self.given.iter().find_map(|&(number, size)| {
                    let found = (r.leaves.contains(&number) && own == to as usize).then_some(there);
                    if r.leaves.contains(&number) { own += size }
                    there += size;
                    found
                })?
            }
        });
        let mut code = r.code.clone();
        for &at in &r.references {
            let next = at + 4;
            let call = code.get(at.checked_sub(1)?) == Some(&0xe8);
            let field = code.get_mut(at..next)?;
            let far = u32::from_le_bytes((&*field).try_into().ok()?);
            let to = place(call, far.wrapping_add(ALONE + next as u32))?;
            field.copy_from_slice(&(to as u32).wrapping_sub((start + next) as u32).to_le_bytes());
        }
        let r = &mut self.routines[k];
        (r.unused, r.start, r.code) = (unused, start, code);
        Some(true)
    }
    fn front(&self) -> String {
        let tables = if self.tables.is_empty() { "Nil".into() } else { literal(&self.tables) };
        let others = if self.given.is_empty() { "Nil".into() } else { format!("Native::Given::numbered({:?})", self.given.iter().map(|g| g.0).collect::<Vec<_>>()) };
        let enter: Vec<_> = self.called.iter().filter(|c| c.enters).map(Called::part).collect();
        let doors = if enter.is_empty() { "Nil".into() } else { format!("Native::entrances_in([{}])", enter.join(", ")) };
        format!("    // The tables of constants, which come first in the code.\n    fn tables → List<u8> {{ {tables} }}\n\n    // Then come the routines that have code of their own.\n    fn others → List<Native::Given> {{ {others} }}\n\n    // Then the second entrances of routines that work on a part of the memory.\n    fn doors → List<Native::Entrance> {{ {doors} }}\n\n")
    }
    fn called(&self, c: usize) -> Option<&Routine> { find(&self.routines, &self.called[c].part(), self.called[c].number) }
    fn routine(&self, f: &Compiled<'_>) -> Option<&Routine> { find(&self.routines, &f.part(), f.number) }

    /// The registered code of an exported function, if a function here calls it. The file
    /// has it once.
    fn registered(&self, f: &Compiled<'_>) -> Option<usize> { self.called.iter().position(|c| c.id != MAIN && f.number.is_some() && c.number == f.number) }
    fn native(&self, f: &Compiled<'_>) -> &str { self.registered(f).map_or("by read", |c| &self.called[c].name) }

    /// Add native code that a function calls, each after that which it calls itself.
    fn add_called(&self, all: &mut Vec<Routine>, calls: &[usize], of: usize, trouble: &'static str) {
        for &c in calls {
            let Called { name, of: function, number, calls, .. } = &self.called[c];
            let part = self.called[c].part();
            if find(all, &part, *number).is_some() { continue }
            self.add_called(all, calls, of, if trouble.is_empty() { CALLS } else { trouble });
            all.push(Routine { name: routines::symbol(function), part, about: format!("The code of `{name}`."), number: *number, calls: calls.clone(), of, trouble, ..Routine::default() })
        }
    }

    /// Why there is no proof for the bytes that the compiler has made.
    fn unproved(&self, questions: &Questions, exports: &[Export<'_>], e: &io::Error) -> io::Error {
        let e = e.to_string();
        match self.routines.iter().max_by_key(|r| r.code.len()) {
            Some(r) if e.contains("ran out of steps") => {
                questions.too_large(self, r);
                refusal(&exports[r.of], &too_long(&format!("`{}` with {} bytes of code", r.name, r.code.len())))
            }
            _ => io::Error::other(format!("the kernel doesn't accept the proof about this code, which is a mistake in Heather:\n{e}")),
        }
    }

    /// All native code that a term made by `by read` calls itself. What that calls is found, too.
    fn callees(&mut self, trial: &mut Elaborated<'_>, i: usize, field: usize) -> Option<Vec<usize>> {
        let direct = needs(trial, trial.body(i)?, field)?;
        direct.into_iter().map(|need| self.callee(trial, need)).collect()
    }
    fn callee(&mut self, trial: &mut Elaborated<'_>, Need { id, name, of }: Need) -> Option<usize> {
        if let Some(at) = self.called.iter().position(|c| c.id == id) { return Some(at) }
        let code = trial.imported_value(id, &mut Fuel::new(STEPS)).ok()?;
        // A function calls only what has code already, so this ends.
        let (needs, leaves, enters) = (needs(trial, &code, NEEDS)?, leaves(trial, &code), enters(trial, &code).is_some());
        let calls = needs.into_iter().map(|need| self.callee(trial, need)).collect::<Option<_>>()?;
        self.called.push(Called { id, name, of, number: number(&code), calls, leaves, enters });
        Some(self.called.len() - 1)
    }
}

/// What was made before from the same files, or what `make` makes now. Whoever measures wants to
/// see it made. `questions` says what is asked with these routines, and first with none chosen.
fn once<const N: usize>(workspace: &Workspace, exports: &[Export<'_>], wanted: &str, questions: impl Fn(&Choice) -> Result<Questions, String>,
    make: impl FnOnce(&dyn Fn(&Choice) -> Result<Questions, String>) -> Result<[Vec<u8>; N], String>) -> Result<[Vec<u8>; N], String>
{
    let first = questions(&Choice::default())?;
    let identity = if trace::on() { None } else { first.identity(exports, wanted) };
    if let Some(files) = identity.and_then(|of| heather_k1_modules::kept(&workspace.library, &of)).and_then(|files| files.try_into().ok()) { return Ok(files) }
    let first = RefCell::new(Some(first));
    let made = make(&|choice| first.take().map_or_else(|| questions(choice), Ok))?;
    if let Some(of) = identity { heather_k1_modules::keep(&workspace.library, &of, &made.each_ref().map(|file| &file[..])) }
    Ok(made)
}

/// The name without its namespaces.
pub(super) fn short(name: &str) -> &str {
    // The types that a function is for have paths of their own, as in `RoomVec::pushed<std::core::u8>`.
    let at = name.split('<').next().unwrap().rfind("::").map_or(0, |i| i + 2);
    &name[at..]
}

/// Let the kernel check some declarations with the compiler at hand. `--timings` shows each question.
fn ask<'c>(client: &'c Client<'_>, about: &str, source: &str) -> io::Result<Elaborated<'c>> {
    let _phase = trace::phase_of("question", about);
    client.elaborate(source)
}

/// Like [`ask`], ensuring the `native` and `spec` registration tables are loaded for call-graph probing.
fn ask_native<'c>(client: &'c Client<'_>, about: &str, source: &str) -> io::Result<Elaborated<'c>> {
    let _phase = trace::phase_of("question", about);
    client.elaborate_native(source)
}

/// Compile the functions, put them in an object file, and have the kernel
/// check the proof about it.
pub(crate) fn make<'a>(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'a>], wishes: Wishes<'_>, call: Option<Call<'_>>) -> Result<Made<'a>, String> {
    make_with(workspace, exports, wishes, call, &|choice| wishes.questions(roots, exports, choice))
}

fn make_with<'a>(workspace: &Workspace, exports: &[Export<'a>], wishes: Wishes<'_>, call: Option<Call<'_>>, questions: &dyn Fn(&Choice) -> Result<Questions, String>) -> Result<Made<'a>, String> {
    let probe = |questions: &Questions| -> Option<String> {
        let mut decls = String::new();
        for (i, (export, module)) in exports.iter().zip(&questions.modules).enumerate() {
            let (signature, _) = questions.source(export, module).ok()?;
            let path = format!("{module}::{}", export.name);
            let term = asked(&path, &signature);
            decls += &format!("    fn probe_{i} → {term} = {term} {{ Refl() }}\n");
        }
        (!decls.is_empty()).then_some(decls)
    };
    routines::choosing(workspace, questions, probe, |questions, client| {
        if let Some(name) = wishes.without {
            let mut trial = ask(client, "find the rule", &questions.question(&format!("{}    fn fewer → Nat {{ 1 * (rules.len() + 1) }}\n    fn all → Nat {{ 1 * ((by rules: Native::Optimize::Rules).len() + 1) }}\n", questions.rules)))?;
            let last = trial.len() - 1;
            if text(&mut trial, last).map_err(io::Error::other)? == text(&mut trial, last - 1).map_err(io::Error::other)? { return Err(io::Error::other(format!("--without={name}: no rule has this name. `--report=NAME` prints the whole names of those that were used"))) }
        }
        // First let the kernel work out what the bytes are.
        let mut code = Code::default();
        let mut functions = exports.iter().zip(&questions.modules).map(|(export, module)| questions.read(client, export, module, &mut code)).collect::<io::Result<Vec<_>>>()?;
        // `heather run` calls the only one.
        let given = call.map(|call| call(&functions[0])).transpose().map_err(io::Error::other)?;
        questions.begin(client, functions.iter().map(|f| natives(f, &code)).collect())?;
        questions.compile_all(client, exports, &functions, &mut code)?;
        questions.separate(client, exports, &mut functions, &mut code)?;
        let reports = if wishes.report { questions.reports(client, &functions, &code) } else { vec![] };
        let mut definitions = definitions(&functions, &code);
        let mut outcomes: String = ["exports", "file"].map(|of| format!("    fn {of}_outcome → Nat {{ Native::{of}_outcome(all, exports) }}\n")).concat();
        if let Some(given) = &given {
            let f = &functions[0];
            let types: Vec<_> = f.params.iter().flat_map(|p| &p.passed).map(|t| t.written()).collect();
            definitions += &format!("    // The arguments, the function, and what its callers know of it.\n    fn given → Native::Vals([{}]) {{ {}(){} }}\n\n", types.join(", "), given.iter().map(|v| format!("({}, ", v.written())).collect::<String>(), ")".repeat(given.len()));
            definitions += &format!("    fn export → Native::Export {{ {} }}\n\n    fn facts → Native::Facts {{ {} }}\n\n", f.exported(), code.routine(f).expect("compiled").facts());
            outcomes += "    fn program_outcome → Nat { Elf::program_outcome(all, export, facts, given) }\n";
        }
        let mut trial = ask(client, "put the file together", &questions.question(&format!("{definitions}{outcomes}")))?;
        let last = trial.len();
        let mut outcome = |back| text(&mut trial, last - back).map_err(io::Error::other);
        let program = given.map(|_| outcome(1)).transpose()?;
        let more = usize::from(program.is_some());
        let (stacks, object) = (outcome(2 + more)?, outcome(1 + more)?);
        if object.is_empty() { return Err(io::Error::other("an object file can't hold these functions: their names or sizes don't fit")) }
        if program.as_ref().is_some_and(Vec::is_empty) { return Err(io::Error::other("a program can't hold this function and its arguments: they are too large")) }
        let mut stacks = &stacks[..];
        for f in &mut functions { f.answer.read(&mut stacks).ok_or_else(|| io::Error::other("the compiler gave no answer"))? }

        // Then have it check that they are, and what follows from that.
        let proof = proof(questions, &definitions, &functions, &code, &object, program.as_deref());
        ask(client, "check the proof", &proof).map_err(|e| code.unproved(questions, exports, &e))?;
        Ok(Made { functions, object, program, proof: questions.alone(proof), reports })
    })
}

/// Functions in an object file, which the kernel has checked. `program` calls the first one.
pub(crate) struct Made<'a> { pub functions: Vec<Compiled<'a>>, pub program: Option<Vec<u8>>, object: Vec<u8>, proof: String, reports: Vec<Result<Report, String>> }

/// The object file, the header and the proof.
pub(super) fn build(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'_>], wishes: Wishes<'_>) -> Result<Output, String> {
    if wishes.report { return build_anew(workspace, exports, wishes, &|choice| wishes.questions(roots, exports, choice)) }
    let wanted = format!("object {} {:?}", wishes.keep_proof, wishes.without);
    let mut kept = once(workspace, exports, &wanted, |choice| wishes.questions(roots, exports, choice), |questions| {
        let made = build_anew(workspace, exports, wishes, questions)?;
        Ok([made.object, made.header.into(), made.proof.into(), made.tested.into(), made.assumed.into()])
    })?.into_iter();
    let object = kept.next().unwrap();
    let [header, proof, tested, assumed] = [(); 4].map(|()| String::from_utf8(kept.next().unwrap()));
    let odd = |_| "what the cache has of this build isn't text".to_owned();
    Ok(Output { object, header: header.map_err(odd)?, proof: proof.map_err(odd)?, reports: vec![], tested: tested.map_err(odd)?, assumed: assumed.map_err(odd)? })
}

fn build_anew(workspace: &Workspace, exports: &[Export<'_>], wishes: Wishes<'_>, questions: &dyn Fn(&Choice) -> Result<Questions, String>) -> Result<Output, String> {
    let made = make_with(workspace, exports, wishes, None, questions)?;
    let mut names: HashSet<String> = made.functions.iter().map(|f| f.name.to_owned()).collect();
    for (f, export) in made.functions.iter().zip(exports) {
        let refuse = |why: String| (export.refuse)(&format!("cannot compile {}: {why}", export.name));
        f.result().map_err(refuse)?;
        for name in f.constructors() {
            if !valid(&name) { return Err(refuse(format!("the header needs the name `{name}` for a constructor of its result, and C names have only letters, digits and `_`"))) }
            if !names.insert(name.clone()) { return Err(refuse(format!("the header would have `{name}` twice, once for a constructor of its result. Rename one of them"))) }
        }
    }
    let (each, about): (Vec<_>, Vec<_>) = made.functions.iter().map(Compiled::declaration).unzip();
    let [tested, assumed] = [0, 1].map(|i| {
        made.functions.iter().zip(&about).filter(|(_, a)| !a[i].is_empty()).map(|(f, a)| format!("\n  {}: {}", f.name, a[i].join("; "))).collect()
    });
    Ok(Output { header: header(&each.concat()), tested, assumed, reports: made.reports, object: made.object, proof: made.proof })
}

/// `reports` has what the optimizer says about each function, if someone asked.
pub(super) struct Output { pub object: Vec<u8>, pub header: String, pub proof: String, pub reports: Vec<Result<Report, String>>, tested: String, assumed: String }

/// What was made, and what someone who uses it can rely on.
pub(super) fn report(made: &Output, count: usize) -> String {
    let these = if count == 1 { "the function in the object file does what the one in Heather says" } else { "the functions in the object file do what the ones in Heather say" };
    let tested = if made.tested.is_empty() { String::new() } else { format!("\nTested at each call, which stops the program if it doesn't hold:{}", made.tested) };
    let assumed = if made.assumed.is_empty() { String::new() } else { format!("\nAssumed about the caller:{}", made.assumed) };
    format!("{TARGET}\nProved: {these}, for all arguments. The header isn't proved, and\ndocs/trust-base.md lists what is assumed about the linker and the system.{tested}{assumed}")
}

impl Answer {
    /// Take one function off what `Native::exports_outcome` says.
    fn read(&mut self, bytes: &mut &[u8]) -> Option<()> {
        let fixed = byte(bytes)? == 1;
        self.below = fixed.then_some(number_in(bytes)?);
        Some(())
    }
}

// Where the terms made by `by read` have these fields. The types come first.
const ROUTINE: usize = 2;
const CODE: usize = 4;
const NEEDS: usize = 5;
const GUARD_NEEDS: usize = 6;
const TESTED: usize = 8;
const OPEN: usize = 11;

/// A list of bits in a term made by `by read`.
fn bits(trial: &Elaborated<'_>, term: &Expr, field: usize) -> Option<Vec<bool>> {
    let (mut rest, mut out) = (term.spine().1.get(field)?.clone(), Vec::new());
    loop {
        let (_, args) = rest.spine();
        let [_, bit, more] = &args[..] else { return Some(out) };
        let Node::Const(id, _) = &**bit else { return None };
        out.push(trial.import(*id)?.name.ends_with("true"));
        rest = more.clone();
    }
}

// For a program, the step that puts the memory in is in native/with_memory.rs.
const NO_HEAP: &str = "it takes blocks of memory, as `Slots::new` does. A program with a `main` gets memory from Linux for them, and an object file has none";

/// Whether the code in a term made by `by read` takes blocks, changes them or reads them: the operation is `Op::owning`.
fn takes_blocks(trial: &Elaborated<'_>, code: &Expr) -> bool {
    let (mut todo, mut seen) = (code.spine().1.get(CODE).cloned().into_iter().collect::<Vec<_>>(), HashSet::default());
    while let Some(e) = todo.pop() {
        if !seen.insert(&raw const *e) { continue }
        if let Node::Const(id, _) = &*e && trial.import(*id).is_some_and(|s| s.module == "native::op" && s.name == "Native::owning") { return true }
        let _ = e.map(&mut todo, |todo, x, _| { todo.push(x.clone()); Ok(x.clone()) }, |_, l| Ok(l.clone()));
    }
    false
}

/// The number of the routine in a term made by `by read`.
fn number(code: &Expr) -> Option<u64> {
    let routine = code.spine().1.get(ROUTINE)?.clone();
    let (_, fields) = routine.spine();
    match &**fields.first()? { &Node::NatLit(n) => Some(n), _ => None }
}

/// Native code that other code calls: the number and the name of its constant,
/// and the function that it is the code of.
struct Need { id: u32, name: String, of: String }

/// What a term made by `by read` calls. `needs` is a function of the program,
/// and gives pairs that say of each one that the program has it.
fn needs(trial: &Elaborated<'_>, code: &Expr, field: usize) -> Option<Vec<Need>> {
    let named = |e: &Expr| {
        let Node::Const(id, _) = &**e else { return None };
        let symbol = trial.import(*id)?;
        Some((*id, format!("{}::{}", symbol.module, symbol.name)))
    };
    if let Some(inside) = enters(trial, code) {
        let (id, name) = named(&inside[2])?;
        let of = trial.in_source(&inside[1]).unwrap_or_else(|| name.clone());
        return Some(vec![Need { id, name, of }])
    }
    let (_, args) = code.spine();
    let Node::Lam(_, all) = &**args.get(field)? else { return None };
    let (mut rest, mut out) = (all.clone(), Vec::new());
    if leaves(trial, code) { return Some(out) }
    loop {
        let (_, args) = rest.spine();
        let [one, more] = &args[..] else { return Some(out) };
        let (_, linked) = one.spine();
        let (id, name) = named(linked.get(2)?)?;
        // Someone can also register code for a function that has no name.
        let of = trial.in_source(&linked[1]).unwrap_or_else(|| name.clone());
        out.push(Need { id, name, of });
        rest = more.clone();
    }
}

/// What native code says of the routine that it calls through its second entrance, if it is such a
/// call: its type, the function, and its code (`Entered` and `Entered_items` in lib/native/growing.hthr).
fn enters(trial: &Elaborated<'_>, code: &Expr) -> Option<Vec<Expr>> {
    let needs = code.spine().1.get(NEEDS)?.clone();
    let (head, args) = needs.spine();
    let Node::Const(id, _) = &**head else { return None };
    matches!(trial.import(*id)?.name.as_str(), "Native::Entered" | "Native::Entered_items").then_some(args)
}

/// Whether native code only asks that the program has no routine of its own in the place of one that
/// the compiler doesn't make (lib/native/program.hthr).
fn leaves(trial: &Elaborated<'_>, code: &Expr) -> bool {
    let Some(needs) = code.spine().1.get(NEEDS).cloned() else { return false };
    let Node::Lam(_, asked) = &*needs else { return false };
    matches!(&**asked.spine().0, Node::Const(id, _) if trial.import(*id).is_some_and(|s| s.name == "Native::Leaves"))
}

const THIS: &str = "this one";

fn too_long(what: &str) -> String {
    format!("the kernel has to run the compiler for the proof, and {what} takes more than the {} million steps that one proof may take.\nSplit the function into shorter ones", STEPS / 1_000_000)
}

/// The bytes that a number stands for. It starts with a 1 for those that begin with zeros.
fn text(trial: &mut Elaborated<'_>, i: usize) -> Result<Vec<u8>, String> { Ok(text_within(trial, i, STEPS)?.0) }

/// The same with another limit, which is for what no proof is about, and with the steps that the kernel needed.
fn text_within(trial: &mut Elaborated<'_>, i: usize, most: u64) -> Result<(Vec<u8>, u64), String> { bytes_of(trial.number(i, most)) }

/// A text that the compiler gives as a number, and the steps that this took.
fn bytes_of(answer: heather_k1::Result<Option<Number>>) -> Result<(Vec<u8>, u64), String> {
    let (words, steps) = answer.map_err(|e| match e {
        heather_k1::Error::Fuel => too_long(THIS),
        e => format!("the kernel can't run the compiler on it ({e:?})"),
    })?.ok_or("the compiler gave no answer")?;
    let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    while bytes.last() == Some(&0) { bytes.pop(); }
    bytes.pop();
    bytes.reverse();
    Ok((bytes, steps))
}

// ## What a call passes

/// What a call passes for a parameter. `closed` is a type that mentions no other parameter.
enum Passed { These(Vec<Type>), Nothing { closed: bool } }

struct Shape { passed: Vec<Passed>, ways: Vec<(String, Vec<Type>)> }

/// Read it off the term that `by read` made, whose parts are written out.
fn shape(trial: &Elaborated<'_>, body: &Expr) -> Option<Shape> {
    let call = |e: &Expr| {
        let (head, args) = e.spine();
        let Node::Const(id, _) = &**head else { return None };
        Some((*id, trial.import(*id)?.name.as_str(), args))
    };
    let items = |mut e: Expr| -> Option<Vec<Expr>> {
        let mut out = Vec::new();
        loop {
            let (_, name, args) = call(&e)?;
            if name == "Nil" || name == "List::Nil" { return Some(out) }
            let [_, head, tail] = &args[..] else { return None };
            out.push(head.clone());
            e = tail.clone();
        }
    };
    let types = |e: &Expr| items(e.clone())?.iter().map(|t| {
        let (_, name, args) = call(t)?;
        let bits = || Some(match call(args.first()?)?.1.rsplit("::").next()? { "w8" => 8, "w16" => 16, "w32" => 32, "w64" => 64, _ => return None });
        Some(match name.rsplit("::").next()? { "bit" => Type::Bit, "word" => Type::Word(bits()?), "buffer" => Type::Buffer(bits()?), _ => return None })
    }).collect::<Option<Vec<_>>>();
    let (_, _, parts) = call(body)?;
    let (mut how, mut passed) = (parts.get(3)?.clone(), Vec::new());
    loop {
        let (_, name, args) = call(&how)?;
        let rest = match name.rsplit("::").next()? {
            "takes" => { passed.push(Passed::These(types(&args[1])?)); &args[6] }
            "knows" => { passed.push(Passed::Nothing { closed: args[0].loose_bvars() == 0 }); &args[4] }
            _ => {
                let ways = items(args[1].clone())?.iter().map(types).collect::<Option<Vec<_>>>()?;
                // The constructors follow their type.
                let result = call(&args[0]).map(|c| c.0);
                let many = ways.len() > 1;
                let names = (1..=ways.len() as u32).map(|i| {
                    let of = result.filter(|_| many).and_then(|id| trial.import(id + i));
                    of.map_or(String::new(), |s| s.name.rsplit("::").next().unwrap().to_owned())
                });
                return Some(Shape { passed, ways: names.zip(ways).collect() })
            }
        };
        let Node::Lam(_, inner) = &**rest else { return None };
        how = inner.clone();
    }
}

/// The functions of a file. Their names include their namespaces.
fn functions<'a>(ast: &'a Ast<'a>) -> Vec<(String, DeclId)> {
    fn add(ast: &Ast<'_>, ids: &[DeclId], scope: &str, all: &mut Vec<(String, DeclId)>) {
        for &id in ids {
            match &ast[id].kind.item {
                Item::Namespace(n, inner) => add(ast, inner, &format!("{scope}{}::", ast[n.kind]), all),
                Item::Mutual(inner) => add(ast, inner, scope, all),
                Item::Fn(h, ..) => {
                    let qualifier: String = heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect();
                    all.push((format!("{scope}{qualifier}{}", ast[h.name.kind]), id))
                }
                _ => {}
            }
        }
    }
    let mut all = vec![];
    add(ast, &ast.roots, "", &mut all);
    all
}

/// The declaration of a function. Its name includes its namespaces.
fn function(ast: &Ast<'_>, name: &str) -> Option<DeclId> { functions(ast).into_iter().find(|f| f.0 == name).map(|f| f.1) }

/// The signature of a function as its source has it, and its parameters: each
/// name, and what was written for it.
fn source_of(source: &str, ast: &Ast<'_>, id: DeclId) -> (String, Vec<(String, String)>) {
    let Item::Fn(h, _, body) = &ast[id].kind.item else { unreachable!("`function` finds only these") };
    let text = |from: u32, to: u32| source.get(from as usize..to as usize).unwrap_or("").split_whitespace().collect::<Vec<_>>().join(" ");
    let signature = text(ast[id].span.start, ast[*body].span.start);
    let params = h.params.iter().map(|p| {
        let (name, ty) = (ast[p.kind.name.kind], ast[p.kind.ty].span);
        (name.to_owned(), format!("{name}: {}", text(ty.start, ty.end)))
    }).collect();
    (signature.trim_end_matches('{').trim_end().to_owned(), params)
}

// ## The proof

/// Bytes as Heather writes them. A long string would be a term that is nested
/// as deeply as it has bytes, so there are lines of them.
fn literal(bytes: &[u8]) -> String {
    lines(bytes.chunks(32).map(|line| format!("b\"{}\"", line.iter().map(|b| format!("\\x{b:02x}")).collect::<String>())))
}

fn lines(each: impl Iterator<Item = String>) -> String { format!("Elf::lines([\n        {}\n    ])", each.collect::<Vec<_>>().join(",\n        ")) }

/// The same for a name, which someone may want to read.
fn short_literal(name: &str) -> String {
    let plain = |b: u8| if matches!(b, b' '..=b'~') && !matches!(b, b'"' | b'\\') { char::from(b).to_string() } else { format!("\\x{b:02x}") };
    format!("b\"{}\"", name.bytes().map(plain).collect::<String>())
}

/// The routines of a file, for the last question and for the proof.
fn routines(code: &Code) -> String {
    let mut out = code.front();
    out += "    // ## The routines\n    // Each one has the place where it starts, what others have to know of it, and its code.\n";
    for (k, r) in code.routines.iter().enumerate() { out += &format!("    // {}\n    fn routine_{k} → Native::Placed {{ {} }}\n\n", r.about, r.written(&literal(&r.code))) }
    let all: Vec<_> = (0..code.routines.len()).map(|k| format!("routine_{k}")).collect();
    out + &format!("    fn all → Native::Contents {{ Native::Contents::mk(tables, others, [{}], doors) }}\n\n", all.join(", "))
}

/// The same with the names that other files can use.
fn definitions(functions: &[Compiled<'_>], code: &Code) -> String {
    let exports: Vec<_> = functions.iter().map(Compiled::exported).collect();
    format!("{}    // The functions that other files can call.\n    fn exports → List<Native::Export> {{ [{}] }}\n\n", routines(code), exports.join(", "))
}

/// A proof for each routine that the compiler makes its bytes, and the term with all of them. More
/// routines make none of these longer. `asks`: whether they may ask the system.
fn made(code: &Code, asks: bool) -> (String, String) {
    let count = code.routines.len();
    let each = (0..count).map(|k| format!("    theorem made_{k}: Native::made(Native::Optimize::in_program(rules, Native::routines(all)), others, all.entrances, Native::layout_in({asks}, all), routine_{k}) = true {{ chain(Refl(), Refl()) }}\n\n")).collect();
    (each, format!("{}(){}", (0..count).map(|k| format!("(made_{k}, ")).collect::<String>(), ")".repeat(count)))
}

/// That the program has all code of some functions, as `link` takes it.
fn linked(calls: &[usize]) -> String { format!("{}(){}", calls.iter().map(|c| format!("(called_{c}, ")).collect::<String>(), ")".repeat(calls.len())) }

/// The same for each function that others call. The theorems speak of a `program`.
fn links(code: &Code) -> String {
    code.called.iter().enumerate().map(|(k, Called { name, calls, leaves, enters, .. })| {
        let needs = if *leaves { "Refl()".into() } else if *enters { format!("(Refl(), called_{})", calls[0]) } else { linked(calls) };
        format!("\n    theorem called_{k}: Native::LinkedCode(_, _, {name}, program) {{ Native::link({name}, program, Refl(), {needs}) }}\n")
    }).collect()
}

fn proof(questions: &Questions, definitions: &str, functions: &[Compiled<'_>], code: &Code, object: &[u8], program: Option<&[u8]>) -> String {
    let mut out = format!("// `heather build` wrote this together with an object file. It says what that file is, and\n// `heather check` proves it again.\n{}\nnamespace Proof {{\n{}{}\n{definitions}    // The compiler makes this code.\n", questions.head, questions.natives.borrow(), questions.rules);
    let (each, made) = made(code, false);
    out += &each;
    out += &format!("    // The object file.\n    fn file → List<u8> {{ {} }}\n\n    theorem file_right: Native::file_ok(all, exports, file) = true {{ chain(Refl(), Refl()) }}\n\n    theorem written: Native::FileMade(all, exports, file) {{ Native::file_made(rules, all, exports, file, {made}, file_right) }}\n\n", literal(object));
    out += "    fn program → Native::Program { Native::program_of(Native::routines(all)) }\n";
    out += &links(code);
    for (i, f) in functions.iter().enumerate() {
        let name = f.name;
        let stack = f.answer.below.map_or("None".into(), |n| format!("Some({n})"));
        let facts = code.routine(f).expect("compiled").facts();
        let right = format!("Elf::Right::mk({i}, Refl(), Refl(), Refl(), chain(Refl(), Refl()), chain(Refl(), Refl()))");
        let link = format!("Native::link({name}::native, program, Refl(), {})", linked(code.registered(f).map_or(&f.calls, |c| &code.called[c].calls)));
        let (note, tested, by) = match &f.guard {
            None => ("", "Nil".into(), format!("exported(written, {name}::native, {right}, {link})")),
            Some(guard) => ("    // If a precondition that is tested doesn't hold, the call stops the program. The list says which are.\n",
                format!("{:?}", guard.tested), format!("exported_tested(written, {name}::native, {name}::tests, {right}, {link}, Refl(), {})", linked(&guard.calls))),
        };
        out += &format!("\n    // Whoever links and loads the file and calls `{name}` gets what `{}` returns.\n{note}    theorem {name}::exported: Elf::Exported(file, tables, b\"{name}\", {name}::native, {facts}, {tested}, {stack}) {{ Elf::{by} }}\n", f.path);
        // Only `heather run` makes a program, and it has one function.
        if let Some(program) = program {
            out += &format!("\n    // Whoever starts a program that calls `{name}` gets what `{}` returns.\n    theorem started: Elf::Runs(Native::file_code(all, exports), tables, (Elf::name_of(all, export)).start, facts, _, _, {name}::native, {tested}, {stack}) {{ Elf::file_runs(written, {name}::native, {name}::exported) }}\n", f.path);
            out += &format!("\n    // This is the program for these arguments.\n    fn program_file → List<u8> {{ {} }}\n\n    theorem program_right: Elf::is_program(Elf::program_for(all, export, facts, given), program_file) = true {{ chain(Refl(), Refl()) }}\n\n    theorem program_written: Elf::program_for(all, export, facts, given) = Some(program_file) {{ Elf::program_is(Elf::program_for(all, export, facts, given), program_file, program_right) }}\n", literal(program));
        }
    }
    out + "}\n"
}

// ## The header

impl Type {
    fn c(self) -> String {
        match self {
            Self::Bit => "bool".into(),
            Self::Word(bits) => format!("uint{bits}_t"),
            Self::Buffer(bits) => format!("uint{bits}_t *"),
        }
    }
    /// How many registers it takes.
    pub fn words(self) -> usize { if matches!(self, Self::Buffer(_)) { 2 } else { 1 } }
}

/// A field `first` that has a register for itself, whatever follows it.
fn whole(t: Type, name: &str) -> String {
    let bytes = match t { Type::Bit => 1, Type::Word(bits) => bits / 8, Type::Buffer(_) => 8 };
    let room = if bytes < 8 { format!("    uint8_t unused[{}];\n", 8 - bytes) } else { String::new() };
    format!("    {} {name};\n{room}", t.c())
}

/// A name that C allows, and that isn't among `taken`.
fn c_name(name: &str, i: usize, taken: &mut Vec<String>) -> String {
    let plain = valid(name) && name != "_";
    let mut out = if plain { name.to_owned() } else { format!("x{i}") };
    while taken.contains(&out) || RESERVED.split_whitespace().any(|word| word == out) { out.push('_') }
    taken.push(out.clone());
    out
}

const RESERVED: &str = "auto break case char const continue default do double else enum extern float for goto if inline int long register restrict return short signed sizeof static struct switch typedef union unsigned void volatile while bool true false alignas alignof asm and or not xor bitand bitor catch class compl constexpr delete explicit export final friend mutable namespace new noexcept nullptr operator private protected public template this throw try typename using virtual main";

/// Functions of the C library that a C compiler knows, or calls by itself.
const LIBC: &str = "memchr memcmp memcpy memmove memset strchr strcmp strcpy strlen strncmp abs div exit free malloc printf";

fn valid(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

/// Why a function can't have this name in C.
pub(super) fn bad_name(name: &str) -> Option<&'static str> {
    let taken = RESERVED.split_whitespace().any(|word| word == name) || name.starts_with('_') || name.ends_with("_t");
    if !valid(name) { Some("C names have only letters, digits and `_`. Rename the function") }
    else if taken { Some("C has another meaning for this name. Rename the function") } else { None }
}

impl Compiled<'_> {
    /// The names of the values that the routine takes, as a list in Heather.
    fn value_names(&self) -> String {
        let all = self.params.iter().flat_map(|p| (0..p.passed.len()).map(move |i| if p.passed.len() == 1 { p.name.clone() } else { format!("{}.{}", p.name, i + 1) }));
        format!("[{}]", all.map(|name| short_literal(&name)).collect::<Vec<_>>().join(", "))
    }

    fn part(&self) -> String { format!("Native::part({}::native)", self.name) }

    /// The function as other files can call it, once it is compiled.
    fn exported(&self) -> String {
        let asks = if self.guard.is_some() { format!("Some({}::tests.name)", self.name) } else { "None".into() };
        format!("Native::Export::mk(b\"{0}\", {0}::native.routine, {1}, {asks})", self.name, self.separate.map_or("None".into(), |k| format!("Some({k})")))
    }

    /// The names in C for the constructors of the result. C has one space of names
    /// for all functions and constants.
    fn constructors(&self) -> impl Iterator<Item = String> + '_ {
        self.ways.iter().filter(|_| self.ways.len() > 1).map(|w| format!("{}_{}", self.name, w.0))
    }

    /// The C type of the result, and the struct that it needs, if any.
    fn result(&self) -> Result<(String, String), String> {
        let words = |way: &[Type]| way.iter().map(|t| t.words()).sum::<usize>();
        let most = self.ways.iter().map(|w| words(&w.1)).max().unwrap_or(0);
        let own = format!("struct {}_result", self.name);
        let fields = if let [(_, way)] = &self.ways[..] {
            match way[..] {
                [] => return Ok(("void".into(), String::new())),
                [t @ (Type::Bit | Type::Word(_))] => return Ok((t.c(), String::new())),
                [t @ Type::Buffer(_)] => format!("    {}items;\n    uint64_t length;\n", t.c()),
                [a, b] if most == 2 => format!("{}    {} second;\n", whole(a, "first"), b.c()),
                _ => return Err(format!("its result takes {most} words, and C can receive two")),
            }
        } else {
            let mut types: Vec<Type> = Vec::new();
            for t in self.ways.iter().flat_map(|w| &w.1) { if !types.contains(t) { types.push(*t) } }
            match types[..] {
                [] => return Ok(("uint64_t".into(), String::new())),
                _ if most > 1 => return Err(format!("its result takes {most} words and the number of the constructor, and C can receive two words in all")),
                [t] => format!("    uint64_t way;\n    {} value;\n", t.c()),
                _ => {
                    let mut taken = Vec::new();
                    let members: String = self.ways.iter().enumerate().filter_map(|(i, w)| Some(format!(" {} {};", w.1.first()?.c(), c_name(&w.0, i, &mut taken)))).collect();
                    format!("    uint64_t way;\n    union {{{members} }} value;\n")
                }
            }
        };
        Ok((own.clone(), format!("{own} {{\n{fields}}};\n")))
    }

    /// Its part of the header, the preconditions that it tests, and what is assumed
    /// about whoever calls it.
    fn declaration(&self) -> (String, [Vec<String>; 2]) {
        let (result, own) = self.result().expect("tested before");
        let mut notes = vec![self.signature.clone()];
        let mut args = Vec::new();
        let mut taken = Vec::new();
        let (mut buffers, mut changed, mut assumed) = (Vec::new(), Vec::new(), Vec::new());
        for (i, p) in self.params.iter().enumerate() {
            for (j, t) in p.passed.iter().enumerate() {
                let own = if p.passed.len() == 1 { p.name.clone() } else { format!("{}_{j}", p.name) };
                let name = c_name(&own, i, &mut taken);
                match t {
                    Type::Bit => { assumed.push(format!("{name} is 0 or 1")); args.push(format!("uint64_t {name}")) }
                    Type::Word(_) => args.push(format!("{} {name}", t.c())),
                    Type::Buffer(_) => {
                        let writes = self.answer.wrote.contains(&(buffers.len() as u8 + FIRST_OWN));
                        let length = c_name(&format!("{name}_length"), i, &mut taken);
                        assumed.push(format!("{name} points to {length} items that can be read{}, or {length} is 0", if writes { " and written" } else { "" }));
                        args.push(format!("{}{}{name}", if writes { "" } else { "const " }, t.c()));
                        args.push(format!("uint64_t {length}"));
                        if writes { changed.push(name.clone()) }
                        buffers.push(name);
                    }
                }
            }
        }
        // Only a precondition can be a parameter that isn't passed.
        let mut tested: Vec<_> = self.params.iter().filter(|p| matches!(p.proofs, Proofs::Tested)).map(Param::claim).collect();
        assumed.extend(self.params.iter().filter(|p| matches!(p.proofs, Proofs::Assumed(_))).map(Param::claim));
        if !changed.is_empty() {
            notes.push(format!("Changes {}.", changed.join(" and ")));
            for (i, name) in changed.iter().enumerate() {
                let others: Vec<_> = buffers.iter().filter(|b| !changed[..=i].contains(b)).cloned().collect();
                if !others.is_empty() { tested.push(format!("{name} has no byte in common with {}", others.join(" or "))) }
            }
        }
        // Lending gives the new value back as a part of the result.
        for p in self.params.iter().filter(|p| p.text.contains(": &mut ")) {
            notes.push(format!("{} is passed by value. Its new value is returned, after any other result.", p.name));
        }
        if self.ways.len() > 1 {
            notes.push(format!("{} one of these: {}.", if own.is_empty() { "Returns" } else { "`way` is" }, self.constructors().collect::<Vec<_>>().join(", ")));
            let without: Vec<_> = self.constructors().zip(&self.ways).filter(|(_, w)| w.1.is_empty()).map(|(name, _)| name).collect();
            if !own.is_empty() && !without.is_empty() { notes.push(format!("With {} there is no value, and the field can hold anything.", without.join(" or "))) }
        }
        // The call leaves the address to return to there, too.
        notes.push(match self.answer.below {
            Some(below) => format!("Uses {} bytes of stack.", 8 * (self.answer.own + below + 1)),
            None => "It calls itself, or something that it calls does. So the stack that it uses depends on the arguments.".into(),
        });
        if LIBC.split_whitespace().any(|name| name == self.name) {
            notes.push(format!("The C library has another `{}`. In a program with this one, nothing can use that one, and\n * the program needs -fno-builtin.", self.name))
        }
        if !tested.is_empty() {
            notes.push("Tested at the start. If one of these doesn't hold, the program stops there:".into());
            notes.extend(tested.iter().map(|a| format!("  - {a}")));
        }
        if !assumed.is_empty() {
            notes.push("Assumed about the caller, who has no proof of it:".into());
            notes.extend(assumed.iter().map(|a| format!("  - {a}")));
        }
        // The header is for callers, and why there is no test is for the author.
        for p in &self.params {
            if let Proofs::Assumed(why) = &p.proofs && let Some(a) = assumed.iter_mut().find(|a| **a == p.claim()) { a.push_str(&format!(" (not tested: {why})")) }
        }
        let notes: String = notes.iter().map(|n| format!(" * {}\n", n.replace("*/", "* /").replace("/*", "/ *"))).collect();
        let args = if args.is_empty() { "void".into() } else { args.join(", ") };
        let names = if self.ways.len() > 1 { format!("enum {{ {} }};\n", self.constructors().collect::<Vec<_>>().join(", ")) } else { String::new() };
        (format!("\n/*\n{notes} */\n{names}{own}{result} {}({args});\n", self.name), [tested, assumed])
    }
}

fn header(each: &str) -> String {
    format!("/* Written by `heather build`. The calls follow the C convention of Linux on x86-64. */\n#pragma once\n#include <stdbool.h>\n#include <stdint.h>\n\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n{each}\n#ifdef __cplusplus\n}}\n#endif\n")
}
