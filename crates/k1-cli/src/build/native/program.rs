//! A program that Linux starts, from a function `main`. No linker takes part, and the proof is
//! about the whole program (`Standalone` in lib/native/whole.hthr).
use super::*;

const PROGRAM: [&[&str]; 13] = [&["native", "arguments"], &["std", "world", "read"], &["std", "world", "input"], &["std", "world", "disk"], &["std", "world", "tell"], &["native", "lent"], &["native", "files"], &["native", "sending"], &["native", "routines"], &["native", "whole"], &["native", "object", "outcome"], &["native", "object", "placed"], &["native", "object", "program"]];

/// What it needs too, if it is lent the memory that asks Linux.
const MEMORY: &[&str] = &["native", "growing"];

/// The bytes that an input or a file can hold at a time (`zero_page` in lib/native/lent.hthr).
const PAGE: usize = 4096;

/// What a program can lend its `main`.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Lent { Input, Output, Errors, Disk, Memory }

impl Lent {
    /// What a parameter is lent, as in `out: &mut Output`. An input can also be any `R: Read`, a disk any `D: Files<R>`,
    /// and an output any `W: Write`. If that parameter is called `errors`, it is for those.
    fn of(param: &str, params: &[(String, String)]) -> Option<Self> {
        let (name, ty) = param.split_once(": ")?;
        let ty = ty.strip_prefix("&mut ")?;
        if let Some(class) = params.iter().find_map(|(of, text)| if of == ty { class_of(text) } else { None }) {
            return match class { "Read" => Some(Self::Input), "Files" => Some(Self::Disk), "Write" if name == "errors" => Some(Self::Errors), "Write" => Some(Self::Output), _ => None }
        }
        [Self::Input, Self::Output, Self::Errors, Self::Disk, Self::Memory].into_iter().find(|k| short(ty) == k.names().0)
    }
    /// Its type, and what Heather calls it elsewhere.
    fn names(self) -> (&'static str, &'static str) {
        match self { Self::Input => ("Input<File<StandardInput>>", "input"), Self::Output => ("Output", "output"), Self::Errors => ("Errors", "errors"), Self::Disk => ("StandardDisk", "disk"), Self::Memory => ("Growing", "memory") }
    }
    /// Whether it needs a page. A program has one.
    fn has_page(self) -> bool { matches!(self, Self::Input | Self::Disk) }
    /// The type of what the routine gets. There is no page in it yet, and in the memory no word.
    fn raw(self) -> String {
        match self { Self::Input => "Native::Unread".into(), Self::Disk => "std::world::disk::LinuxDisk".into(), Self::Memory => "std::memory::space::Space".into(), _ => format!("std::world::output::{}", self.names().0) }
    }
    pub(super) fn written(self) -> String { format!("Native::Lent::{}", self.names().1) }
    fn given(self) -> String {
        let thing = format!("o.thing(x86::Thread::Proceeds::About::{})", self.names().1);
        if self == Self::Memory { format!("{}::mk(Nil, {thing})", self.raw()) } else { format!("{}::mk({thing})", self.raw()) }
    }
    /// The same with its proofs, as an argument. The memory has no words.
    fn passed(self, small: &str) -> String { format!("{}{small}{}", self.given(), if self == Self::Memory { ", Refl()" } else { "" }) }
}

/// The class of a parameter that is a type, as in `R: Read`, `W: Write` or `D: Files<R>`.
fn class_of(param: &str) -> Option<&str> {
    let class = short(param.split_once(": ")?.1);
    ["Read", "Files", "Write"].into_iter().find(|name| class.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with('<')))
}

/// Whether a parameter is for the arguments of the program.
fn is_arguments(param: &str) -> bool { param.split_once(": ").is_some_and(|(_, ty)| matches!(ty.split_once('<'), Some(("List", "Text>" | "List<u8>>")))) }

/// How `main` is called, and what comes back. `args` is the place of the arguments among its parameters.
/// If it `fails`, it returns a `Result`. This is what `errors` makes a status of it with, and `errors` is lent
/// for that. So more can be lent than the first `own` things, which `main` takes itself.
/// If it is `quiet`, it says no status, and the program that needs one says 0.
pub(super) struct Shape { pub args: Option<usize>, pub lent: Vec<Lent>, own: usize, status: bool, quiet: bool, fails: Option<&'static str> }

impl Shape {
    /// A program has memory for the page of its input, or of its files.
    fn page(&self) -> usize { if self.lent.iter().any(|k| k.has_page()) { PAGE } else { 0 } }
    /// The same as Heather writes it.
    pub(super) fn room(&self) -> String {
        match (self.page(), self.args.is_some()) { (0, false) => "Native::Room::none".into(), (count, args) => format!("Native::Room::mk(Native::Width::w8, {count}, {args})") }
    }
    /// Whether Linux starts a function of its own, and not `main`.
    fn is_wrapped(&self) -> bool { self.quiet || self.own < self.lent.len() || self.page() > 0 || self.args.is_some() || self.fails.is_some() || self.lent.contains(&Lent::Memory) }
    /// What `started` gets in front of all that `main` is lent.
    fn first(&self, page: &str, args: &str) -> String {
        let page = if self.page() > 0 { format!("{page}, ") } else { String::new() };
        if self.args.is_some() { page + args + ", " } else { page }
    }

    /// What Linux starts. That is `main` itself, if nothing needs a page, it has no memory, takes no arguments and it
    /// can't fail. Else the input or the disk gets the page first, which is zeros, as all memory of a program at its start.
    /// And the arguments are read from the stack. The memory that asks Linux has no words yet. And an `Err` becomes a line and a status.
    fn starts(&self, path: &str) -> (String, String) {
        if !self.is_wrapped() { return (String::new(), path.to_owned()) }
        let nested = |all: Vec<String>, open: &str, close: &str, none: &str| all.into_iter().rev().reduce(|rest, one| format!("{open}{one}, {rest}{close}")).unwrap_or_else(|| none.into());
        let types: Vec<_> = self.lent.iter().map(|k| k.raw()).collect();
        let lent: Vec<_> = self.lent.iter().zip(&types).map(|(k, ty)| format!("{}: {ty}{}", k.names().1, if *k == Lent::Memory { ", none: memory.words = Nil" } else { "" })).collect();
        let result = nested([if self.status { vec!["u8".into()] } else { vec![] }, types].concat(), "Pair<", ">", "Unit");
        let owned: String = self.lent.iter().map(|k| match k {
            Lent::Input => "        let mut input := std::world::read::Input::new(std::world::linux::File { raw: std::world::input::StandardInput { thing: input.thing, page: page } });\n".into(),
            Lent::Disk => "        let mut disk := std::world::disk::StandardDisk::new(disk, page);\n".into(),
            Lent::Memory => "        let mut memory := native::growing::begun(memory, none);\n".into(),
            other => format!("        let mut {0} := {0};\n", other.names().1),
        }).collect();
        let mut passed: Vec<_> = self.lent[..self.own].iter().map(|k| format!("&mut {}", k.names().1)).collect();
        if let Some(i) = self.args { passed.insert(i, "args".into()) }
        let call = format!("{path}({})", passed.join(", "));
        let mut back = if self.status { vec!["status".to_owned()] } else { vec![] };
        back.extend(self.lent.iter().map(|k| match k {
            Lent::Input => "Native::Unread { thing: input.inner.raw.thing }".into(),
            Lent::Disk => "disk.raw".into(),
            Lent::Memory => "memory.space".into(),
            _ => k.names().1.to_owned(),
        }));
        // A call that changes nothing has to be given a name.
        let call = if let Some(status) = self.fails { format!("let answer := {call};\n        let status := errors.{status}(answer)") } else if self.quiet && self.own == 0 { format!("let _ := {call};\n        let status: u8 := 0") } else if self.quiet { format!("{call};\n        let status: u8 := 0") } else if self.status { format!("let status := {call}") } else if self.lent.is_empty() { format!("let _ := {call}") } else { call };
        let back = nested(back, "(", ")", "()");
        let list = |first: String| -> String { first.split_terminator(", ").map(str::to_owned).chain(lent.iter().cloned()).collect::<Vec<_>>().join(", ") };
        let names: String = self.lent.iter().map(|k| if *k == Lent::Memory { "memory, none" } else { k.names().1 }).collect::<Vec<_>>().join(", ");
        let started = format!("    // `main` with all that it gets.
    fn started({}) → {result} {{\n{owned}        {call};\n        {back}\n    }}\n\n", list(self.first("page: List<u8>", "args: List<List<u8>>")));
        if self.args.is_none() { return (started, "started".into()) }
        (format!("{started}    // The arguments are on the stack, which begins at `from`.
    fn start({}) → {result} {{ started({}{names}) }}\n\n",
            list(self.first("page: List<u8>", "from: u64, stack: List<u8>")), self.first("page", "arguments(from, stack)")).replace(", )", ")"), "start".into())
    }
}

impl Shape {
    /// How the status and the things come back, from what `after` is: the status first, and then each thing.
    fn back(&self) -> String {
        // The status comes first, and lending gives each thing back.
        let count = self.lent.len() + usize::from(self.status);
        let back: String = (0..count).map(|i| {
            let at = match (i, i + 1 == count) { (_, true) => format!("after{}", ".snd".repeat(i)), _ => format!("after{}.fst", ".snd".repeat(i)) };
            let lent = i.checked_sub(usize::from(self.status)).map(|i| self.lent[i]);
            format!("({at}{}, ", if matches!(lent, None | Some(Lent::Memory)) { "" } else { ".thing" })
        }).collect();
        format!("{back}(){}", ")".repeat(count))
    }

    /// What a program with memory from Linux says of the `main` of its source, for the things of the world `o`: what `main` returns, and
    /// why its code returns that. `runs` is `Native::runs` for it.
    pub(super) fn old_main(&self, runs: &str) -> (String, String) {
        let list = |first: &str, small: &str| [first.to_owned()].into_iter().filter(|x| !x.is_empty()).chain(self.lent.iter().map(|k| k.passed(small))).collect::<Vec<_>>().join(", ");
        let returned = |first: &str| format!("{{
            let after := started({});
            {}
        }}", list(first, ""), self.back());
        if self.page() == 0 { return (returned(""), format!("λ o => {runs}({})", list("", ", ((), ())"))) }
        let (main, page) = (returned("page"), PAGE - 1);
        let ran = format!("λ o => Native::Owning::InHeap::ran_with_page(program, there.main, there.ks, {page}, Refl(), Native::lent_from(o, there.ks), λ page => {main}, λ page small => {runs}({}))", list("page, (small, ())", ", ((), ())"));
        (returned(&format!("Native::Owning::InHeap::first_page({page})")), ran)
    }
}

/// The file, and the proof about it.
pub(crate) struct Program { pub file: Vec<u8>, pub proof: String }

pub(crate) fn report() -> String {
    format!("{TARGET}\nProved: when Linux starts the program, that asks for what `main` in Heather asks for, and then for its\nend. docs/trust-base.md lists what is assumed about Linux.")
}

/// Whether only a program can pass something for this parameter.
pub(super) fn only_here(param: &str, params: &[(String, String)]) -> bool { Lent::of(param, params).is_some() }

/// Whether a file has a `main`. One that can't be read may have it where the error is, and `make` says what is wrong there.
pub(crate) fn there(source: &str) -> bool {
    let ast = parse_file(source);
    !ast.errors.is_empty() || function(&ast, "main").is_some()
}

/// Compile `main` with all that it calls, and have the kernel check the proof about it.
pub(crate) fn make(workspace: &Workspace, roots: &files::Roots, main: &Export<'_>, keep_proof: bool) -> Result<Program, String> {
    let exports = std::slice::from_ref(main);
    // A `main` that isn't lent the memory doesn't wait for the proofs about it.
    let source = std::fs::read_to_string(&main.entry).unwrap_or_default();
    let blocks = with_memory::has_blocks(roots, main);
    let modules: Vec<_> = PROGRAM.into_iter().chain(source.contains("Growing").then_some(MEMORY)).chain(with_memory::MEMORY.into_iter().filter(|_| blocks)).collect();
    let questions = |chosen: &[routines::Chosen]| Questions::new(roots, exports, keep_proof, &modules, None, chosen);
    routines::choosing(questions, |questions| questions.ask(workspace, |client| {
        let refuse = |why: &str| refusal(main, why);
        let mut code = Code::default();
        let (mut function, shape) = questions.main(client, main, &questions.modules[0], &mut code, blocks)?;
        if blocks && let Some(program) = with_memory::make(questions, client, main, &mut function, &shape, &mut code)? { return Ok(program) }
        let functions = [function];
        questions.compile_all(client, exports, &functions, &mut code).map_err(|e| {
            let e = e.to_string();
            // The page of the disk goes with an opened file, and so does what Linux will answer.
            let open = shape.lent.contains(&Lent::Disk) && e.contains("a buffer as it was before it changed");
            io::Error::other(if open { format!("{e}.\nAre two files open at once, or is one not closed? `disk.close(file)` gives the disk back what the file took with it") } else { e })
        })?;
        let [function] = &functions;
        let names: Vec<_> = shape.lent.iter().map(|k| k.written()).collect();
        let definitions = format!("{rules}\n{}    // The program: all its routines, and what `main` is lent.
    fn whole → Native::Standalone {{
        Native::Standalone {{
            parts: Native::routines(all),
            code: all.compiled,
            name: main::native.routine.name,
            room: {},
            lent: [{}],
            status: {},
        }}
    }}\n\n", routines(&functions, &code), shape.room(), names.join(", "), shape.status, rules = questions.rules);
        let mut trial = ask(client, "compile the program", &questions.question(&format!("{definitions}    fn outcome → Nat {{ whole.outcome }}\n")))?;
        let last = trial.len() - 1;
        let file = match &text(&mut trial, last).map_err(|e| refuse(&e))?[..] {
            [1, file @ ..] if !file.is_empty() => file.to_vec(),
            [1, ..] | [0] => return Err(refuse("a file can't hold it: it is too large")),
            [0, why @ ..] => return Err(refuse(&String::from_utf8_lossy(why))),
            _ => return Err(refuse("the compiler gave no answer")),
        };
        let proof = proof(&questions.head, &definitions, function, &shape, &code, &file);
        ask(client, "check the proof", &proof).map_err(|e| code.unproved(questions, exports, &e))?;
        Ok(Program { file, proof: questions.alone(proof) })
    }))
}

impl Questions {
    /// Read `main`, and see what it is lent and what it returns. If there may be `blocks`, the program needs a status and the errors.
    fn main<'a>(&self, client: &Client<'_>, export: &Export<'a>, module: &str, code: &mut Code, blocks: bool) -> io::Result<(Compiled<'a>, Shape)> {
        let refuse = |why: &str| refusal(export, why);
        let path = format!("{module}::{}", export.name);
        let (signature, params) = self.source(export, module)?;
        // The parameters say all that a program has to know, so nothing else is asked first.
        let (mut args, mut lent) = (None, Vec::new());
        for (_, text) in params.iter().filter(|p| class_of(&p.1).is_none()) {
            if is_arguments(text) {
                if args.replace(lent.len()).is_some() { return Err(refuse("it takes a `List<Text>` twice, and a program has one list of arguments")) }
                continue
            }
            let Some(k) = Lent::of(text, &params) else {
                return Err(refuse(&format!("a program has nothing to pass for `{text}`. It has `args: List<Text>`, and it can lend `input: &mut Input<File<StandardInput>>`, `disk: &mut StandardDisk`, `out: &mut Output`, `errors: &mut Errors` and `memory: &mut Growing`")))
            };
            if lent.contains(&k) { return Err(refuse(&format!("it takes `&mut {}` twice, and a program has one", k.names().0))) }
            // Rooms for more than one page: issues/executables-without-a-linker.md.
            if k.has_page() && lent.iter().any(|k: &Lent| k.has_page()) { return Err(refuse("it takes an input and a disk. Each needs memory for what comes, and a program has one page so far")) }
            lent.push(k);
        }
        let result = signature.rsplit_once(')').and_then(|(_, rest)| rest.trim().strip_prefix(['→', '-'])).map(|ty| ty.trim_start_matches('>').trim());
        let (status, fails) = match result {
            None | Some("" | "Unit" | "()") => (false, None),
            Some("u8") => (true, None),
            Some("Result<Unit, Error>") => (true, Some("status_of")),
            Some("Result<u8, Error>") => (true, Some("status")),
            Some(ty) => return Err(refuse(&format!("it returns `{ty}`. A program can return its exit status, a `u8`, or a `Result<Unit, Error>` or `Result<u8, Error>`"))),
        };
        let own = lent.len();
        // A program that needs memory can run out of it, and says so.
        if (fails.is_some() || blocks) && !lent.contains(&Lent::Errors) { lent.push(Lent::Errors) }
        let shape = Shape { args, lent, own, status: status || blocks, quiet: blocks && !status, fails };
        let (before, path) = shape.starts(&path);
        let said = |e: io::Error| e.to_string().replace(&format!("{module}::"), "");
        let mut trial = ask(client, "read the function", &self.question(&format!("{before}    fn code → Native({path}) {{ by read }}\n")))
            .map_err(|e| { let why = self.unread(module, said(e)); refuse(&if blocks && shape.args.is_some() { format!("{}.\nWithout it: {why}", with_memory::NO_ARGS) } else { why }) })?;
        let last = trial.len() - 1;
        let calls = code.callees(&mut trial, last, NEEDS).ok_or_else(|| refuse("the reader's answer isn't code"))?;
        let number = trial.body(last).and_then(number);
        let main = Compiled { name: "main", before, after: String::new(), path, signature, params: vec![], ways: vec![], number, calls, guard: None, separate: None, answer: Answer::default() };
        Ok((main, shape))
    }
}

/// The module that says what the file is.
fn proof(head: &str, definitions: &str, main: &Compiled<'_>, shape: &Shape, code: &Code, file: &[u8]) -> String {
    let given: Vec<_> = shape.lent.iter().map(|k| k.passed("")).collect();
    let back = shape.back();
    let wrapped = shape.is_wrapped();
    let call = |page: &str, args: &str| {
        if wrapped { return format!("started({}{})", shape.first(page, args), given.join(", ")).replace(", )", ")") }
        if given.is_empty() { main.path.clone() } else { format!("{}({})", main.path, given.join(", ")) }
    };
    let runs = format!("Native::runs(main::native, program, Native::link(main::native, program, Refl(), {}))", linked(&main.calls));
    let mut passed = vec![];
    if shape.page() > 0 { passed.push("m.xs, (Native::page_small(m.xs, m.long), ())".to_owned()) }
    if shape.args.is_some() { passed.push("m.from, ((), ()), m.stack, (m.few, ())".to_owned()) }
    passed.extend(shape.lent.iter().map(|k| k.passed(", ((), ())")));
    let runs = if passed.is_empty() { runs } else { format!("{runs}({})", passed.join(", ")) };
    // What the routine gives, if `main` gets this page and these arguments.
    let gives = |page: &str, args: &str| format!("Native::Returns(program)(whole.routine, Native::main_given(whole.room, whole.lent, m, o), Inl({{
            let after := {};
            {back}
        }}))", call(page, args));
    let zeros = "Native::zero_page";
    // The page is zeros at first.
    let mut returns = runs;
    if shape.page() > 0 { returns = format!("Native::along(λ(page: List<u8>) => {}, m.zeros, {returns})", gives("page", "arguments(m.from, m.stack)")) }
    // And what is on the stack are the arguments.
    if shape.args.is_some() { returns = format!("Native::along(λ(args: List<List<u8>>) => {}, m.has, {returns})", gives(zeros, "args")) }
    let (returns, call) = (format!("λ o {} {} => {returns}", if shape.args.is_some() { "args" } else { "_" }, if wrapped { "m" } else { "_" }), call(zeros, "args"));
    let args = if shape.args.is_some() { "args" } else { "_" };
    let (each, made) = made(code, true);
    format!("// `heather build` wrote this together with a program. It says what that file is, and
// `heather check` proves it again.
{head}
namespace Proof {{
{definitions}    fn program → Native::Program() {{ Native::program_of(whole.parts) }}
{}
    // The status that `main` returns, and how the things of the program are then.
    fn main → whole.Main {{
        λ {args} o => {{
            let after := {call};
            {back}
        }}
    }}

    theorem does: whole.Does(main) {{ Native::Standalone::Does::mk(⟨_, Refl()⟩, {returns}) }}

    // The compiler makes this code.
{each}    // `whole.code` is `all.compiled`. Said by itself, nothing begins to work out what the tests give.
    theorem tested(ok: whole.code.ok = true): all.compiled.ok = true {{ ok }}

    theorem right: whole.Right {{ λ ok => Native::pieces_compile(rules, all, {made}, tested(ok)) }}

    fn file → List<u8> {{ {} }}

    // This is the file with it.
    theorem passes: whole.passes(file) = true {{ chain(Refl(), Refl()) }}

    // Whoever starts the file gets what `main` says.
    theorem made: whole.Made(main, file) {{ whole.made(right, main, does, file, passes) }}
}}
", links(code), literal(file))
}
