//! A program that Linux starts, from a function `main`. No linker takes part, and the proof is
//! about the whole program (`Standalone` in lib/native/whole.hthr).
use super::*;

const PROGRAM: [&[&str]; 16] = [&["native", "arguments"], &["std", "world", "read"], &["std", "world", "input"], &["std", "world", "disk"], &["std", "world", "tell"], &["std", "world", "paged"], &["native", "lent"], &["native", "paged"], &["native", "in_bytes"], &["native", "files"], &["native", "sending"], &["native", "whole"], &["native", "object", "format"], &["native", "object", "outcome"], &["native", "object", "placed"], &["native", "object", "program"]];

/// What it needs too, if it is lent the memory that asks Linux.
const MEMORY: &[&str] = &["native", "growing"];
/// What it needs too, if its files come in whole lines: the disk, and how a search goes through a text.
const LINES: [&[&str]; 2] = [&["std", "world", "line_disk"], &["native", "lines"]];
/// The bytes that an input or a file can hold at a time (`zero_input` in lib/native/lent.hthr).
const PAGE: usize = 1 << 16;
/// If they come in whole lines, a line has to fit (`zero_lines`).
const LINES_PAGE: usize = 1 << 24;
/// The one of its output also has two numbers: how much waits there, and what went wrong (`Paged` in std::world::paged).
const OUT_ROOM: usize = 4096 + 16;

/// What a program can lend its `main`.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Lent { Input, Output, Errors, Disk, SplitDisk, Lines, Memory }

impl Lent {
    /// What a parameter is lent, as in `out: &mut Output`. An input can also be any `R: Read`, a disk any `D: Files<R>`,
    /// and an output any `W: Write`. If that parameter is called `errors`, it is for those. With `R: WholeLines` the
    /// files come in whole lines.
    fn of(param: &str, params: &[(String, String)]) -> Option<Self> {
        let (name, ty) = param.split_once(": ")?;
        let ty = ty.strip_prefix("&mut ")?;
        let class = |ty: &str| params.iter().find(|p| p.0 == ty).and_then(|p| Some((class_of(&p.1)?, p.1.as_str())));
        if let Some((name_of_class, text)) = class(ty) {
            let lines = || text.split_once('<').and_then(|(_, file)| class(file.trim_end_matches('>'))).is_some_and(|c| c.0 == "WholeLines");
            return match name_of_class { "Read" => Some(Self::Input), "Files" => Some(if lines() { Self::Lines } else { Self::Disk }), "Write" if name == "errors" => Some(Self::Errors), "Write" => Some(Self::Output), _ => None }
        }
        [Self::Input, Self::Output, Self::Errors, Self::Disk, Self::SplitDisk, Self::Lines, Self::Memory].into_iter().find(|k| short(ty) == k.names().0)
    }
    /// Its type, and what Heather calls it elsewhere.
    fn names(self) -> (&'static str, &'static str) {
        match self { Self::Input => ("Input<File<StandardInput>>", "input"), Self::Output => ("Output", "output"), Self::Errors => ("Errors", "errors"), Self::Disk => ("StandardDisk", "disk"), Self::SplitDisk => ("SplitDisk", "disk"), Self::Lines => ("LineDisk", "disk"), Self::Memory => ("Growing", "memory") }
    }
    /// Each program has one input page, shared by these entry point choices.
    fn has_page(self) -> bool { matches!(self, Self::Input | Self::Disk | Self::SplitDisk | Self::Lines) }
    /// The type of what the routine gets. There is no page in it yet, and in the memory no word.
    fn raw(self) -> String {
        match self { Self::Input => "Native::Unread".into(), Self::Disk | Self::Lines => "std::world::disk::LinuxDisk".into(), Self::SplitDisk => "std::world::channel::FilePool".into(), Self::Memory => "std::memory::space::Space".into(), _ => format!("std::world::output::{}", self.names().0) }
    }
    pub(super) fn written(self) -> String { format!("Native::Lent::{}", self.names().1) }
    fn given(self) -> String {
        if self == Self::SplitDisk { return "Native::Owning::InFiles::initial_pool(Native::Owning::InFiles::disk_of(o), s)".into() }
        let thing = format!("o.thing(x86::Thread::Proceeds::About::{})", self.names().1);
        if self == Self::Memory { format!("{}::mk(Nil, {thing})", self.raw()) } else { format!("{}::mk({thing})", self.raw()) }
    }
    /// The same with its proofs, as an argument. The memory has no words.
    fn passed(self, small: &str) -> String { format!("{}{small}{}", self.given(), if self == Self::Memory { ", Refl()" } else { "" }) }
}

/// The class of a parameter that is a type, as in `R: Read`, `W: Write`, `D: Files<R>` or `R: WholeLines`.
fn class_of(param: &str) -> Option<&str> {
    let class = short(param.split_once(": ")?.1);
    ["Read", "Files", "Write", "WholeLines"].into_iter().find(|name| class.strip_prefix(name).is_some_and(|rest| rest.is_empty() || rest.starts_with('<')))
}

/// Whether a parameter is for the arguments of the program.
fn is_arguments(param: &str) -> bool { param.split_once(": ").is_some_and(|(_, ty)| matches!(ty.split_once('<'), Some(("List", "Text>" | "List<u8>>")))) }

/// How `main` is called, and what comes back. `args` is the place of the arguments among its parameters.
/// If it `fails`, it returns a `Result`. This is what `errors` makes a status of it with, and `errors` and the name
/// of the program are there for that. So more can be lent than the first `own` things, which `main` takes itself.
/// The status for an `Err` is 1, or what `main::failed()` says, if there is one.
/// With `in_bytes`, the errors are any `E: Write`, and a text goes there byte by byte, so that `f"cat: {name}"` needs no place.
/// If it is `quiet`, it says no status, and a program that needs one says 0.
/// With `paged`, its output is any `W: Write` and has a page in front, which is sent at the end. That can fail, so such a
/// program has a status and can tell an error, whatever `main` returns. `gives` says that this is a `u8`.
pub(super) struct Shape { pub args: Option<usize>, pub lent: Vec<Lent>, own: usize, pub status: bool, quiet: bool, fails: Option<&'static str>, failed: bool, in_bytes: bool, paged: bool, gives: bool }

impl Shape {
    /// The disk keeps a separate page for names so a buffered reader
    /// can stay open while its destination is being created.
    fn split(&self) -> bool { self.lent.contains(&Lent::SplitDisk) }

    /// Whether its input or its files have a page.
    fn reads(&self) -> bool { self.lent.iter().any(|k| k.has_page()) }
    /// The first room of a program is for that page, or for the one of its output.
    fn page(&self) -> usize { if self.lent.contains(&Lent::Lines) { LINES_PAGE } else if self.reads() { PAGE } else if self.paged { OUT_ROOM } else { 0 } }
    /// The second room holds the stack address, then either the name page or the output page.
    fn behind(&self) -> usize { if self.split() || self.reads() && self.paged { OUT_ROOM + 8 } else { 0 } }
    /// The same as Heather writes it.
    pub(super) fn room(&self) -> String {
        match (self.page(), self.asks_words()) { (0, false) => "Native::Room::none".into(), (count, words) => format!("Native::Room::mk(Native::Width::w8, {count}, {words}, {})", self.behind()) }
    }
    /// Whether it can tell an error, with its name in front.
    fn tells(&self) -> bool { self.fails.is_some() || self.paged }
    /// Whether it needs something that it was started with: its arguments, or its name for an `Err`.
    fn asks_words(&self) -> bool { self.args.is_some() || self.tells() || self.split() }
    /// Whether Linux starts a function of its own, and not `main`.
    fn is_wrapped(&self) -> bool { self.quiet || self.own < self.lent.len() || self.page() > 0 || self.asks_words() || self.in_bytes || self.lent.contains(&Lent::Memory) }
    /// What `started` gets in front of all that `main` is lent.
    fn first(&self, page: &str, out_page: &str, name: &str, args: &str) -> String {
        [(self.reads(), page), (self.paged || self.split(), out_page), (self.tells(), name), (self.args.is_some(), args)].into_iter().filter(|x| x.0).map(|x| format!("{}, ", x.1)).collect()
    }

    /// The type of what comes back from `main`.
    fn result(&self) -> String {
        let types = self.lent.iter().map(|k| k.raw());
        nested(self.status.then(|| "u8".into()).into_iter().chain(types).collect(), "Pair<", ">", "Unit")
    }

    /// What Linux starts. That is `main` itself, if nothing needs a page, it has no memory, takes no arguments and it
    /// can't fail. Else the input or the disk gets the page first, which is zeros, as all memory of a program at its start.
    /// And the arguments are read from the stack. The memory that asks Linux has no words yet. And an `Err` becomes a line and a status.
    fn starts(&self, path: &str, signature: &str) -> (String, String) {
        if !self.is_wrapped() { return (String::new(), path.to_owned()) }
        let types: Vec<_> = self.lent.iter().map(|k| k.raw()).collect();
        let result = self.result();
        let lent: Vec<_> = self.lent.iter().zip(&types).map(|(k, ty)| format!("{}: {ty}{}", k.names().1, if *k == Lent::Memory { ", none: memory.words = Nil" } else { "" })).collect();
        let owned: String = self.lent.iter().map(|k| match k {
            Lent::Input => "        let mut input := std::world::read::Input::new(std::world::linux::File { raw: std::world::input::StandardInput { thing: input.thing, page: page } });\n".into(),
            Lent::Disk => "        let mut disk := std::world::disk::StandardDisk::new(disk, page);\n".into(),
            Lent::SplitDisk => "        let mut disk := std::world::split_disk::SplitDisk::new(disk, out_page, page);\n".into(),
            Lent::Lines => "        let mut disk := std::world::line_disk::LineDisk::new(disk, page);\n".into(),
            Lent::Memory => "        let mut memory := native::growing::begun(memory, none);\n".into(),
            Lent::Output if self.paged => "        let mut output := std::world::paged::Paged::new(output, out_page);\n".into(),
            Lent::Errors if self.in_bytes => "        let mut errors := std::world::in_bytes::InBytes { inner: errors };\n".into(),
            other => format!("        let mut {0} := {0};\n", other.names().1),
        }).collect();
        let mut passed: Vec<_> = self.lent[..self.own].iter().map(|k| format!("&mut {}", k.names().1)).collect();
        if let Some(i) = self.args { passed.insert(i, "args".into()) }
        let call = if passed.is_empty() { asked(path, signature) } else { format!("{path}({})", passed.join(", ")) };
        let mut back = if self.status { vec!["status".to_owned()] } else { vec![] };
        back.extend(self.lent.iter().map(|k| match k {
            Lent::Input => "Native::Unread { thing: input.inner.raw.thing }".into(),
            Lent::Disk => "disk.raw".into(),
            Lent::SplitDisk => "disk.pool".into(),
            Lent::Lines => "disk.inner.raw".into(),
            Lent::Memory => "memory.space".into(),
            Lent::Errors if self.in_bytes => "errors.inner".into(),
            Lent::Output if self.paged => "output.inner".into(),
            _ => k.names().1.to_owned(),
        }));
        // What an `Err` becomes.
        let (errors, failed) = (if self.in_bytes { "errors.inner" } else { "errors" }, if self.failed { format!("{path}::failed()") } else { "1".into() });
        // A call that changes nothing has to be given a name.
        let call = if self.paged {
            // What waits in the page goes out.
            let closes = |by: &str, said: &str| format!("let status := {errors}.{by}(&mut output, name, {failed}, {said})");
            match self.fails {
                Some(by) => format!("let said := {call};\n        {}", closes(if by == "status" { "closes" } else { "closes_of" }, "said")),
                None if self.gives => format!("let said := {call};\n        {}", closes("closes", "Ok(said)")),
                None => format!("{call};\n        {}", closes("closes", "Ok(0)")),
            }
        } else if let Some(status) = self.fails { format!("let answer := {call};\n        let status := {errors}.{status}(name, {failed}, answer)") } else if self.quiet && self.own == 0 { format!("let _ := {call};\n        let status: u8 := 0") } else if self.quiet { format!("{call};\n        let status: u8 := 0") } else if self.status { format!("let status := {call}") } else if self.lent.is_empty() { format!("let _ := {call}") } else { call };
        let back = nested(back, "(", ")", "()");
        let list = |first: String| -> String { first.split_terminator(", ").map(str::to_owned).chain(lent.iter().cloned()).collect::<Vec<_>>().join(", ") };
        let names: String = self.lent.iter().map(|k| if *k == Lent::Memory { "memory, none" } else { k.names().1 }).collect::<Vec<_>>().join(", ");
        let started = format!("    // `main` with all that it gets.
    fn started({}) → {result} {{\n{owned}        {call};\n        {back}\n    }}\n\n", list(self.first("page: List<u8>", "out_page: List<u8>", "name: List<u8>", "args: List<List<u8>>")));
        if !self.asks_words() { return (started, "started".into()) }
        if self.behind() > 0 {
            let words = "Native::stack_from(behind), stack";
            return (format!("{started}    // The stack address comes first in the second room.
    fn start({}) → {result} {{ started({}{names}) }}\n\n",
                list("page: List<u8>, behind: List<u8>, stack: List<u8>, ".into()), self.first("page", "Native::out_page(behind)", &format!("Arguments::name({words})"), &format!("arguments({words})"))), "start".into())
        }
        (format!("{started}    // The name and the arguments are on the stack, which begins at `from`.
    fn start({}) → {result} {{ started({}{names}) }}\n\n",
            list(format!("{}from: u64, stack: List<u8>, ", if self.page() > 0 { "page: List<u8>, " } else { "" })), self.first("page", "page", "Arguments::name(from, stack)", "arguments(from, stack)")).replace(", )", ")"), "start".into())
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
            format!("({at}{}, ", if matches!(lent, None | Some(Lent::Memory | Lent::SplitDisk)) { "" } else { ".thing" })
        }).collect();
        format!("{back}(){}", ")".repeat(count))
    }
}

fn nested(all: Vec<String>, open: &str, close: &str, none: &str) -> String { all.into_iter().rev().reduce(|rest, one| format!("{open}{one}, {rest}{close}")).unwrap_or_else(|| none.into()) }

/// Where the program's call stack lives at runtime.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum StackMode {
    /// Use the kernel-provided stack from `execve` (default).
    #[default]
    System,
    /// Place the call stack in a dedicated `PF_R | PF_W` BSS `PT_LOAD` segment.
    Segment,
}

impl StackMode {
    /// As `Native::StackMode` in Heather.
    pub(super) fn written(self) -> &'static str {
        match self {
            Self::System => "Native::StackMode::system",
            Self::Segment => "Native::StackMode::segment",
        }
    }
}

/// Build options specific to standalone executables (`--stack`, `--pie`, `--note`, `--contract`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Options {
    pub stack: StackMode,
    pub pie: bool,
    pub note: bool,
    pub want_contract: bool,
}

/// The file, optional rendered system contract, and the proof about it.
pub(crate) struct Program { pub file: Vec<u8>, pub contract: String, pub proof: String }

/// The same source entry point and options apply through both lowering passes.
#[derive(Clone, Copy)]
pub(super) struct Build<'a, 'b> {
    pub questions: &'a Questions,
    pub client: &'a Client<'b>,
    pub main: &'a Export<'a>,
    pub shape: &'a Shape,
    pub options: Options,
}

impl Build<'_, '_> {
    pub(super) fn finish(self, code: &Code, emitted: Emitted, proof: String) -> io::Result<Program> {
        let exports = std::slice::from_ref(self.main);
        ask(self.client, "check the proof", &proof).map_err(|e| code.unproved(self.questions, exports, &e))?;
        let contract = String::from_utf8(emitted.contract.unwrap_or_default())
            .map_err(|_| io::Error::other("the contract the compiler made isn't text"))?;
        Ok(Program { file: emitted.file, contract, proof: self.questions.alone(proof) })
    }
}

/// Raw kernel-emitted outputs for a standalone executable prior to proof checking.
pub(super) struct Emitted {
    pub file: Vec<u8>,
    pub contract: Option<Vec<u8>>,
    pub note_payload: Option<Vec<u8>>,
    pub receipt: Option<String>,
}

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

/// Reuse a pre-started entry search across the `Questions::new` call inside `f`.
pub(in crate::build) fn with_search<T>(
    roots: &files::Roots,
    entries: &[&Path],
    search: files::Search,
    f: impl FnOnce() -> T,
) -> T {
    with_prepared_search(roots, entries, search, f)
}

/// Compile `main` with all that it calls, and have the kernel check the proof about it.
pub(crate) fn make(workspace: &Workspace, roots: &files::Roots, main: &Export<'_>, keep_proof: bool, options: Options) -> Result<Program, String> {
    make_in(workspace, roots, main, keep_proof, options, files::Search::start(&[main.entry.as_path()], roots.clone()).ok())
}

/// Like [`make`], reusing the caller's already-discovered entry search.
pub(in crate::build) fn make_with_search(
    workspace: &Workspace,
    roots: &files::Roots,
    main: &Export<'_>,
    keep_proof: bool,
    options: Options,
    search: files::Search,
) -> Result<Program, String> {
    make_in(workspace, roots, main, keep_proof, options, Some(search))
}

fn make_in(
    workspace: &Workspace,
    roots: &files::Roots,
    main: &Export<'_>,
    keep_proof: bool,
    options: Options,
    search: Option<files::Search>,
) -> Result<Program, String> {
    let exports = std::slice::from_ref(main);
    // A `main` that isn't lent the memory doesn't wait for the proofs about it.
    let fallback;
    let source = match search.as_ref().and_then(|s| s.files().iter().find(|f| f.entry)) {
        Some(entry) => entry.text.as_str(),
        None => {
            fallback = std::fs::read_to_string(&main.entry).unwrap_or_default();
            fallback.as_str()
        }
    };
    let blocks = search.as_ref().is_some_and(|s| with_memory::has_blocks(s.files()));
    // A helper or comment mentioning SplitDisk must not switch the whole
    // program to NativeOn. Use the same parameter test as main_shape.
    let split = source.contains("SplitDisk") && {
        let ast = parse_file(source);
        function(&ast, main.name).is_some_and(|id| {
            let (_, params) = source_of(source, &ast, id);
            params.iter().any(|(_, param)| Lent::of(param, &params) == Some(Lent::SplitDisk))
        })
    };
    let modules: Vec<_> = PROGRAM
        .into_iter()
        .chain(source.contains("Growing").then_some(MEMORY))
        .chain(["WholeLines", "LineDisk"].iter().any(|name| source.contains(name)).then_some(LINES).into_iter().flatten())
        .chain(split.then_some(with_files::FILES).into_iter().flatten())
        .chain(with_memory::MEMORY.into_iter().filter(|_| blocks))
        .chain((options.want_contract || options.note).then_some(CONTRACT))
        .chain(options.note.then_some(NOTE))
        .collect();
    let wanted = format!("program {keep_proof} {:?} {} {} {}", options.stack, options.pie, options.note, options.want_contract);
    let search = RefCell::new(search);
    let [file, contract, proof] = once(workspace, exports, &wanted,
        |choice| Questions::new_with_search(roots, exports, &[], keep_proof, &modules, None, choice, false, search.borrow_mut().take()),
        |questions| anew(workspace, main, questions, blocks, options).map(|made| [made.file, made.contract.into(), made.proof.into()]))?;
    let odd = |_| "what the cache has of this program isn't text".to_owned();
    Ok(Program { file, contract: String::from_utf8(contract).map_err(odd)?, proof: String::from_utf8(proof).map_err(odd)? })
}

/// Ask the kernel to emit the standalone executable (with optional page-0 `PT_NOTE` notes) and
/// optional rendered system contract for `whole`.
pub(super) fn emit_program(
    questions: &Questions,
    client: &Client<'_>,
    main: &Export<'_>,
    whole_defs: &str,
    options: Options,
) -> io::Result<Emitted> {
    let refuse = |why: &str| refusal(main, why);
    let exports = std::slice::from_ref(main);
    let stack = options.stack.written();
    let pie = options.pie;
    let mut extra = String::new();
    let receipt = options.note.then(|| questions.source_receipt(exports, &format!("executable {:?} {pie}", options.stack)));
    let res_doc = questions.resource_doc.borrow();
    if let Some(doc) = res_doc.as_ref()
        && (options.want_contract || options.note)
    {
        extra += &format!("    fn resource_doc → Native::Contract::ResourceDoc {{ {} }}\n", doc.written());
    }
    if options.want_contract {
        if res_doc.is_some() {
            extra += &format!("    fn contract_outcome → Nat {{ Native::Contract::standalone_contract_with_resources_outcome(whole, {pie}, {stack}, resource_doc) }}\n");
        } else {
            extra += &format!("    fn contract_outcome → Nat {{ Native::Contract::standalone_contract_outcome(whole, {pie}, {stack}) }}\n");
        }
    }
    if let Some(receipt) = &receipt {
        let note_expr = if res_doc.is_some() {
            format!("Native::Contract::standalone_note_payload_with_resources(whole, {pie}, {stack}, resource_doc)")
        } else {
            format!("Native::Contract::standalone_note_payload(whole, {pie}, {stack})")
        };
        extra += &format!(
            "    fn note_payload_val → List<u8> {{ {note_expr} }}\n    fn note_payload_outcome → Nat {{ Native::answer(note_payload_val) }}\n    fn notes_val → List<Elf::Note> {{ Native::Contract::heather_notes(note_payload_val, Some({})) }}\n",
            text_literal(receipt),
        );
    }
    drop(res_doc);
    let outcome = match (options.pie, options.note) {
        (false, false) => "whole.outcome()",
        (true, false) => "whole.pie_outcome()",
        (false, true) => "whole.outcome_with_notes(notes_val)",
        (true, true) => "whole.pie_outcome_with_notes(notes_val)",
    };
    extra += &format!("    fn outcome → Nat {{ {outcome} }}\n");
    let mut trial = ask(client, "compile the program", &questions.question(&format!("{whole_defs}{extra}")))?;
    let mut eval = |name: &str| -> io::Result<Vec<u8>> {
        let idx = trial.find(name).ok_or_else(|| refuse("the compiler gave no answer"))?;
        text(&mut trial, idx).map_err(|e| refuse(&e))
    };
    let file = match &eval("Proof::outcome")?[..] {
        [1, file @ ..] if !file.is_empty() => file.to_vec(),
        [1, ..] | [0] => return Err(refuse("a file can't hold it: it is too large")),
        [0, why @ ..] => return Err(refuse(&String::from_utf8_lossy(why))),
        _ => return Err(refuse("the compiler gave no answer")),
    };
    let contract = if options.want_contract { Some(eval("Proof::contract_outcome")?) } else { None };
    let note_payload = if options.note { Some(eval("Proof::note_payload_outcome")?) } else { None };
    Ok(Emitted { file, contract, note_payload, receipt })
}

/// Render the pinned `contract`, `note_payload`, `notes`, `file`, `passes`, and `made` section
/// of a standalone executable's `proof.hthr`. When `--contract` and `--note` are both omitted,
/// this matches the pre-existing proof text byte-for-byte.
pub(super) fn proof_tail(questions: &Questions, emitted: &Emitted, options: Options, promised: bool) -> String {
    let pie = options.pie;
    let stack = options.stack.written();
    let res_doc = questions.resource_doc.borrow();
    let mut out = String::new();
    if let Some(doc) = res_doc.as_ref()
        && (emitted.contract.is_some() || emitted.note_payload.is_some())
    {
        out += &format!(
            "    // Summary of whole-program resource verification and trusted `register resource_primitive` leaves.\n    fn resource_doc → Native::Contract::ResourceDoc {{ {} }}\n\n",
            doc.written(),
        );
    }
    if let Some(contract) = &emitted.contract {
        if res_doc.is_some() {
            out += &format!(
                "    // The system contract, rendered from `whole` and `resource_doc`.\n    fn contract → List<u8> {{ {} }}\n\n    theorem contract_right: Native::Contract::is_standalone_contract_with_resources(whole, {pie}, {stack}, resource_doc, contract) = true {{ chain(Refl(), Refl()) }}\n\n    theorem contract_is: Native::Contract::render_standalone_contract_with_resources(whole, {pie}, {stack}, resource_doc) = contract {{ Native::Contract::standalone_contract_with_resources_is(whole, {pie}, {stack}, resource_doc, contract, contract_right) }}\n\n",
                literal(contract),
            );
        } else {
            out += &format!(
                "    // The system contract, rendered from `whole`.\n    fn contract → List<u8> {{ {} }}\n\n    theorem contract_right: Native::Contract::is_standalone_contract(whole, {pie}, {stack}, contract) = true {{ chain(Refl(), Refl()) }}\n\n    theorem contract_is: Native::Contract::render_standalone_contract(whole, {pie}, {stack}) = contract {{ Native::Contract::standalone_contract_is(whole, {pie}, {stack}, contract, contract_right) }}\n\n",
                literal(contract),
            );
        }
    }
    if let (Some(note_payload), Some(receipt)) = (&emitted.note_payload, &emitted.receipt) {
        if res_doc.is_some() {
            out += &format!(
                "    // The compact ELF note contract payload and pre-emission source receipt embedded in page 0.\n    fn note_payload → List<u8> {{ {} }}\n\n    theorem note_payload_right: Native::Contract::is_standalone_note_with_resources(whole, {pie}, {stack}, resource_doc, note_payload) = true {{ chain(Refl(), Refl()) }}\n\n    theorem note_payload_is: Native::Contract::standalone_note_payload_with_resources(whole, {pie}, {stack}, resource_doc) = note_payload {{ Native::Contract::standalone_note_with_resources_is(whole, {pie}, {stack}, resource_doc, note_payload, note_payload_right) }}\n\n    fn notes → List<Elf::Note> {{ Native::Contract::heather_notes(note_payload, Some({})) }}\n\n",
                literal(note_payload), text_literal(receipt),
            );
        } else {
            out += &format!(
                "    // The compact ELF note contract payload and pre-emission source receipt embedded in page 0.\n    fn note_payload → List<u8> {{ {} }}\n\n    theorem note_payload_right: Native::Contract::is_standalone_note(whole, {pie}, {stack}, note_payload) = true {{ chain(Refl(), Refl()) }}\n\n    theorem note_payload_is: Native::Contract::standalone_note_payload(whole, {pie}, {stack}) = note_payload {{ Native::Contract::standalone_note_is(whole, {pie}, {stack}, note_payload, note_payload_right) }}\n\n    fn notes → List<Elf::Note> {{ Native::Contract::heather_notes(note_payload, Some({})) }}\n\n",
                literal(note_payload), text_literal(receipt),
            );
        }
    }
    drop(res_doc);
    let (spec_arg, spec_call, comment) = if promised {
        ("promise", "promise, keeps", "Whoever starts the file gets something that keeps the promise.")
    } else {
        ("main", "main, does", "Whoever starts the file gets what `main` says.")
    };
    if options.note {
        let (passes, made_ty, made_call) = match (pie, promised) {
            (false, false) => ("passes_with_notes", "MadeWithNotes", "made_with_notes"),
            (true, false) => ("pie_passes_with_notes", "MadePieWithNotes", "made_pie_with_notes"),
            (false, true) => ("passes_with_notes", "MadeSoWithNotes", "made_so_with_notes"),
            (true, true) => ("pie_passes_with_notes", "MadePieSoWithNotes", "made_pie_so_with_notes"),
        };
        out += &format!(
            "    fn file → List<u8> {{ {} }}\n\n    // This is the file with it.\n    theorem passes: whole.{passes}(notes, file) = true {{ chain(Refl(), Refl()) }}\n\n    // {comment}\n    theorem made: whole.{made_ty}({spec_arg}, notes, file) {{ whole.{made_call}(right, {spec_call}, notes, file, passes) }}\n",
            literal(&emitted.file),
        );
    } else {
        let (passes, made_ty, made_call) = match (pie, promised) {
            (false, false) => ("passes", "Made", "made"),
            (true, false) => ("pie_passes", "MadePie", "made_pie"),
            (false, true) => ("passes", "MadeSo", "made_so"),
            (true, true) => ("pie_passes", "MadePieSo", "made_pie_so"),
        };
        out += &format!(
            "    fn file → List<u8> {{ {} }}\n\n    // This is the file with it.\n    theorem passes: whole.{passes}(file) = true {{ chain(Refl(), Refl()) }}\n\n    // {comment}\n    theorem made: whole.{made_ty}({spec_arg}, file) {{ whole.{made_call}(right, {spec_call}, file, passes) }}\n",
            literal(&emitted.file),
        );
    }
    out
}

fn anew(workspace: &Workspace, main: &Export<'_>, questions: &dyn Fn(&Choice) -> Result<Questions, String>, blocks: bool, options: Options) -> Result<Program, String> {
    let exports = std::slice::from_ref(main);
    let probe = |questions: &Questions| -> Option<String> {
        let module = &questions.modules[0];
        let (signature, shape) = questions.main_shape(main, module, blocks).ok()?;
        questions.main_fits.set(shape.is_wrapped() && shape.args.is_none());
        let path = format!("{module}::{}", main.name);
        let (before, started) = shape.starts(&path, &signature);
        let term = if before.is_empty() { asked(&started, &signature) } else { started };
        Some(format!("{before}    fn probe_0 → {term} = {term} {{ Refl() }}\n"))
    };
    routines::choosing(workspace, questions, probe, |questions, client| {
        let mut code = Code::default();
        let (mut function, shape) = questions.main(client, main, &questions.modules[0], &mut code, blocks)?;
        // A `main` that calls itself has native code of its own already.
        let known = natives(&function, &code);
        let mut begin_trial = if *questions.natives.borrow() != known {
            Some(questions.begin(client, known)?)
        } else {
            None
        };
        if questions.has_resources {
            let mut owned;
            let trial = match begin_trial.as_mut() {
                Some(t) => t,
                None => {
                    owned = ask(client, "inspect linear resources", &questions.question(""))?;
                    &mut owned
                }
            };
            resources::check(questions, client, exports, std::slice::from_ref(&function), &code, trial)?;
        }
        let build = Build { questions, client, main, shape: &shape, options };
        if let Some(disk_at) = shape.lent.iter().position(|k| *k == Lent::SplitDisk) {
            return with_files::make(build, &mut function, &mut code, disk_at, blocks)
        }
        if blocks && let Some(program) = with_memory::make(build, &mut function, &mut code, None)? { return Ok(program) }
        let functions = [function];
        questions.compile_all(client, exports, &functions, &mut code).map_err(|e| {
            let e = e.to_string();
            // StandardDisk lends its page to the reader and holds an empty
            // constant in its place. Trying another open before the first
            // close can therefore fail the check on writes to constants.
            let busy = shape.lent.contains(&Lent::Disk) && e.contains("it writes to a table of constants")
                && questions.resource_doc.borrow().as_ref().is_some_and(|doc|
                    doc.primitives.iter().any(|p| p == "std::world::disk::StandardDisk::open"));
            let old = shape.lent.iter().any(|k| matches!(k, Lent::Disk | Lent::Lines))
                && e.contains("a buffer as it was before it changed");
            io::Error::other(if busy {
                format!("{e}.\nIf one file is already open, `StandardDisk` has lent it the page. Use `disk.close(file)` before the next open, or use `SplitDisk` for several files.")
            } else if old {
                format!("{e}.\nAre two files open at once, or is one not closed? `disk.close(file)` gives the disk back what the file took with it")
            } else { e })
        })?;
        let [function] = &functions;
        let names: Vec<_> = shape.lent.iter().map(|k| k.written()).collect();
        let definitions = format!("{rules}\n{}    // The program: all its routines, and what `main` is lent.
    fn whole → Native::Standalone {{
        Native::Standalone {{
            parts: Native::routines(all),
            code: all.compiled(),
            name: main::native.routine.name,
            room: {},
            lent: [{}],
            status: {},
            stack: {},
        }}
    }}\n\n", routines(&code), shape.room(), names.join(", "), shape.status, options.stack.written(), rules = questions.rules);
        let emitted = emit_program(questions, client, main, &definitions, options)?;
        let proof = proof(questions, &format!("{}{definitions}", questions.natives.borrow()), function, &shape, &code, &emitted, options);
        build.finish(&code, emitted, proof)
    })
}

impl Questions {
    /// Inspect `main`'s signature and derive its program `Shape` without elaborating it.
    fn main_shape(&self, export: &Export<'_>, module: &str, blocks: bool) -> io::Result<(String, Shape)> {
        let refuse = |why: &str| refusal(export, why);
        let (signature, params) = self.source(export, module)?;
        // The parameters say all that a program has to know, so nothing else is asked first.
        let (mut args, mut lent) = (None, Vec::new());
        for (_, text) in params.iter().filter(|p| class_of(&p.1).is_none()) {
            if is_arguments(text) {
                if args.replace(lent.len()).is_some() { return Err(refuse("it takes a `List<Text>` twice, and a program has one list of arguments")) }
                continue
            }
            let Some(k) = Lent::of(text, &params) else {
                return Err(refuse(&format!("a program has nothing to pass for `{text}`. It has `args: List<Text>`, and it can lend `input: &mut Input<File<StandardInput>>`, `disk: &mut StandardDisk`, `disk: &mut SplitDisk`, `out: &mut Output`, `errors: &mut Errors` and `memory: &mut Growing`")))
            };
            if lent.contains(&k) { return Err(refuse(&format!("it takes `&mut {}` twice, and a program has one", k.names().0))) }
            if k.has_page() && lent.iter().any(|k: &Lent| k.has_page()) {
                if k != Lent::Input && !lent.contains(&Lent::Input) {
                    return Err(refuse("it takes two disks. A program can borrow the disk once. Use one `SplitDisk` to open several files"))
                }
                return Err(refuse("it takes an input and a disk. Both need the program's one input page"))
            }
            lent.push(k);
        }
        let result = signature.rsplit_once(')').map_or(&signature[..], |(_, rest)| rest);
        let result = result.split_once('→').or_else(|| result.split_once("->")).map(|(_, ty)| ty.trim());
        let (status, fails) = match result {
            None | Some("" | "Unit" | "()") => (false, None),
            Some("u8") => (true, None),
            Some("Result<Unit, Error>") => (true, Some("status_of")),
            Some("Result<u8, Error>") => (true, Some("status")),
            Some(ty) => return Err(refuse(&format!("it returns `{ty}`. A program can return its exit status, a `u8`, or a `Result<Unit, Error>` or `Result<u8, Error>`"))),
        };
        let own = lent.len();
        // A split disk needs the second page for names, leaving an
        // unbuffered Output even for a generic writer.
        let paged = !lent.contains(&Lent::SplitDisk) && params.iter().any(|p| !p.1.ends_with("&mut Output") && Lent::of(&p.1, &params) == Some(Lent::Output));
        // A program that needs memory can run out of it, and says so.
        if (fails.is_some() || blocks || paged) && !lent.contains(&Lent::Errors) { lent.push(Lent::Errors) }
        let failed = self.settings(export, module, fails.is_some() || paged)?;
        // An output for errors of any kind.
        let any = params.iter().any(|p| p.0 == "errors" && !p.1.ends_with("&mut Errors") && Lent::of(&p.1, &params) == Some(Lent::Errors));
        let in_bytes = any;
        let shape = Shape { args, lent, own, status: status || blocks || paged, quiet: blocks && !status && !paged, fails, failed, in_bytes, paged, gives: result == Some("u8") };
        Ok((signature, shape))
    }

    /// Read `main`, and see what it is lent and what it returns. If there may be `blocks`, the program needs a status and the errors.
    fn main<'a>(&self, client: &Client<'_>, export: &Export<'a>, module: &str, code: &mut Code, blocks: bool) -> io::Result<(Compiled<'a>, Shape)> {
        let refuse = |why: &str| refusal(export, why);
        let path = format!("{module}::{}", export.name);
        let (signature, shape) = self.main_shape(export, module, blocks)?;
        self.main_fits.set(shape.is_wrapped() && shape.args.is_none());
        let (before, path) = shape.starts(&path, &signature);
        let term = if before.is_empty() { asked(&path, &signature) } else { path.clone() };
        let said = |e: io::Error| e.to_string().replace(&format!("{module}::"), "");
        let is_on = shape.lent.contains(&Lent::SplitDisk);
        let native = if is_on {
            format!("{before}    fn main::native → NativeOn({term}) {{ by read }}\n\n")
        } else {
            native_of("main", &before, &term, "by read")
        };
        let mut trial = self.begin(client, native).map_err(|e| refuse(&self.unread(client, module, &before, &term, said(e))))?;
        let last = trial.len() - 1;
        self.learn(&trial, last);
        let calls = if is_on {
            let body = trial.body(last).ok_or_else(|| refuse("the reader's answer isn't code"))?.clone();
            with_files::callees(&mut trial, code, &body).map_err(|e| refuse(&e))?
        } else {
            code.callees(&mut trial, last, NEEDS).ok_or_else(|| refuse("the reader's answer isn't code"))?
        };
        let number = trial.body(last).and_then(number);
        let main = Compiled { name: "main", before, after: String::new(), path, signature, params: vec![], ways: vec![], number, remarks: vec![], is_on, calls, direct_needs: vec![], guard: None, separate: None, answer: Answer::default() };
        Ok((main, shape))
    }
}

impl Questions {
    /// Whether the file has a `main::failed`. A function that looks like it and isn't is an error, since the program
    /// would take no notice of it.
    fn settings(&self, export: &Export<'_>, module: &str, fails: bool) -> io::Result<bool> {
        let refuse = |why: &str| refusal(export, &format!("{why}\nThe exit status for an `Err` is 1, or what `fn {}::failed() → u8` gives", export.name));
        let file = self.files.iter().find(|f| f.name == *module).unwrap();
        let ast = parse_file(&file.text);
        let mut there = false;
        for (name, id) in functions(&ast) {
            let Some(short) = name.strip_prefix(export.name).and_then(|rest| rest.strip_prefix("::")) else { continue };
            let (signature, params) = source_of(&file.text, &ast, id);
            let a_status = params.is_empty() && signature.rsplit_once(')').is_some_and(|(_, ty)| ty.trim().trim_start_matches(['→', '-', '>']).trim() == "u8");
            match (short, a_status) {
                ("failed", true) if fails => there = true,
                ("failed", true) => return Err(refuse(&format!("it can't fail, so nothing asks for `{name}`. Return a `Result<u8, Error>`"))),
                ("failed", false) => return Err(refuse(&format!("`{name}` takes nothing and gives a `u8`"))),
                (_, true) => return Err(refuse(&format!("nothing asks for `{name}`"))),
                _ => {}
            }
        }
        Ok(there)
    }
}

/// What `main` in Heather says of a program, `whole`, and why its routine does that: a function of this `name` and a theorem.
/// The theorem goes from the call that the routine makes to the one that the function makes, one step after the other
/// (`Standalone::Gives` in lib/native/whole.hthr).
pub(super) fn said_of(main: &Compiled<'_>, shape: &Shape, whole: &str, name: &str, does: &str) -> String {
    let given: Vec<_> = shape.lent.iter().map(|k| k.passed("")).collect();
    let call = |of: &str, first: String| {
        let all = format!("{first}{}", given.join(", "));
        // A function that takes nothing is its value, and `main` is written as it is declared.
        if all.is_empty() { if of == main.path { asked(of, &main.signature) } else { of.to_owned() } } else { format!("{of}({})", all.trim_end_matches(", ")) }
    };
    let wrapped = shape.is_wrapped();
    let started_with = |page: &str, out_page: &str, name: &str, args: &str| if wrapped { call("started", shape.first(page, out_page, name, args)) } else { call(&main.path, String::new()) };
    let started = |page: &str, out_page: &str, words: &str| started_with(page, out_page, &format!("Arguments::first({words})"), &format!("Arguments::rest({words})"));
    let split = shape.lent.contains(&Lent::SplitDisk);
    let runs = if split {
        format!("Native::runs_on(main::native, Native::channel_foreign_env, program, Native::link_on(main::native, Native::channel_foreign, program, Refl(), {}))", linked(&main.calls))
    } else {
        format!("Native::runs(main::native, program, Native::link(main::native, program, Refl(), {}))", linked(&main.calls))
    };
    // What the routine gets: the pages, and where its words are.
    let two = shape.behind() > 0;
    let (mut first, mut passed) = (String::new(), vec![]);
    // Its page, or the one of its output if it doesn't read.
    let (page, small) = match shape.page() { PAGE => ("Native::zero_input", "input_small"), LINES_PAGE => ("Native::zero_lines", "lines_small"), _ => ("Native::zero_room", "room_small") };
    let blank = "Native::zero_room";
    if shape.page() > 0 {
        first += "m.xs, ";
        passed.push(format!("m.xs, (Native::{small}(m.xs, m.long), ())"))
    }
    if two {
        first += "m.second, m.stack, ";
        passed.push("m.second, (Native::second_small(m.second, m.second_long), ()), m.stack, (m.few, ())".to_owned())
    } else if shape.asks_words() {
        first += "m.from, m.stack, ";
        passed.push("m.from, ((), ()), m.stack, (m.few, ())".to_owned())
    }
    passed.extend(shape.lent.iter().map(|k| k.passed(", ((), ())")));
    let runs = if passed.is_empty() { runs } else { format!("{runs}({})", passed.join(", ")) };
    let from = if two { "Arguments::word(m.second, 0)" } else { "m.from" };
    let here = format!("Arguments::words({from}, m.stack)");
    let mut steps = vec![(call(&main.path, first), runs)];
    let mut step = |now: String, why: String| steps.push((now, why));
    let at = |x: &str, now: String, is: &str| format!("{whole}.gives_at(λ({x}) => {now}, {is}, _)");
    let behind = if two { "Native::out_page(m.second)" } else { "m.xs" };
    let raw_args = format!("arguments({from}, m.stack)");
    let first_here = format!("Arguments::first({here})");
    let rest_here = format!("Arguments::rest({here})");
    if shape.tells() {
        step(started_with("m.xs", behind, &first_here, &raw_args), at("name: List<u8>", started_with("m.xs", behind, "name", &raw_args), &format!("Arguments::first_words({from}, m.stack).symm")));
    }
    if shape.args.is_some() {
        step(started_with("m.xs", behind, &first_here, &rest_here), at("args: List<List<u8>>", started_with("m.xs", behind, &first_here, "args"), &format!("Arguments::rest_words({from}, m.stack).symm")));
    }
    if shape.page() > 0 { step(started(page, if two { behind } else { blank }, &here), at("page: List<u8>", started("page", if two { behind } else { "page" }, &here), "m.zeros")) }
    if two {
        step(started(page, blank, &here), at("page: List<u8>", started(page, "page", &here), "Native::out_page_is(m.second, m.second_long, m.blank)"));
        step(started(page, blank, "Arguments::words(m.from, m.stack)"), at("from: u64", started(page, blank, "Arguments::words(from, m.stack)"), "m.kept(Refl())"));
    }
    // And what is on the stack are the words.
    if shape.asks_words() { step(started(page, blank, "words"), at("words: List<List<u8>>", started(page, blank, "words"), "m.has")) }
    let says = started(page, blank, "words");
    let last = steps.len() - 1;
    let inputs = if split { "program, o, m, s" } else { "o, m" };
    let steps: String = steps.iter().enumerate().map(|(i, (now, why))| {
        let why = if i == 0 { why.clone() } else { why.replace(", _)", &format!(", given_{})", i - 1)) };
        format!("            have given_{i}: {whole}.Gives({inputs}, {now}, {name}_back) := {why};\n")
    }).collect();
    if split {
        return format!("
    fn {name}_back(after: {}) → Native::Vals({whole}.back()) {{ {} }}

    // The source main for every assignment of replies to the control and file streams.
    fn {name} → {whole}.Main() {{ λ words o s => {name}_back({says}) }}

    theorem {does}: {whole}.Does(program, {name}) {{
        λ o words m s => {{
{steps}            given_{last}
        }}
    }}
", shape.result(), shape.back())
    }
    format!("
    // How the things of the program are after `main`, from what it gives back. The status comes first.
    fn {name}_back(after: {}) → Native::Vals(Native::back_types({whole}.status, {whole}.lent)) {{ {} }}

    // The status that `main` returns, and how the things of the program are then. `words` are its name and its arguments.
    fn {name} → {whole}.Main() {{ λ words o => {name}_back({}) }}

    theorem {does}: {whole}.Does({name}) {{
        Native::Standalone::Does::mk(⟨_, Refl()⟩, λ o words m => {{
{steps}            given_{last}
        }})
    }}
", shape.result(), shape.back(), says)
}

/// The module that says what the file is.
fn proof(questions: &Questions, definitions: &str, main: &Compiled<'_>, shape: &Shape, code: &Code, emitted: &Emitted, options: Options) -> String {
    let (each, made) = made(code, true);
    let tail = proof_tail(questions, emitted, options, false);
    let res_proof = questions.resource_proof.borrow();
    format!("// `heather build` wrote this together with a program. It says what that file is, and
// `heather check` proves it again.
{}
namespace Proof {{
{definitions}{res_proof}    fn program → Native::Program {{ Native::program_of(whole.parts) }}
{}{}
    // The compiler makes this code.
{each}    // `whole.code` is `all.compiled()`. Said by itself, nothing begins to work out what the tests give.
    theorem tested(ok: whole.code.ok = true): all.compiled().ok = true {{ ok }}

    theorem right: whole.Right() {{ λ ok => Native::pieces_compile(rules, all, {made}, tested(ok)) }}

{tail}}}
", questions.head, links(code), said_of(main, shape, "whole", "main", "does"))
}
