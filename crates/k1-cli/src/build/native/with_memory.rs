//! A program with a vector gets its memory from Linux, and its source says nothing about that.
//!
//! In the code that the reader makes of such a program there are blocks, and nobody says where they lie. Here each routine
//! that needs it gets the memory (`new_part_of` in lib/native/owning/program_on_linux.hthr), and the program starts with
//! it. The proof says: it does what `main` says, or Linux gave no more memory, and then it says `out of memory`
//! (lib/native/promised.hthr).
use super::{program::{Build, Lent, Program, Shape, StackMode}, *};

/// What such a program is made with, and what the proof is about.
pub(super) const MEMORY: [&[&str]; 3] = [&["native", "room_vec"], &["native", "owning", "program_on_linux"], &["native", "owning", "asked"]];

/// The file of the library that a function needs for a block.
const BLOCK: &str = "std::memory::slots";

/// Whether the files of a program have blocks. If they do, the program can still do without.
pub(super) fn has_blocks(roots: &files::Roots, main: &Export<'_>) -> bool {
    let Ok(files) = files::discover_all(&[main.entry.as_path()], roots.clone()) else { return false };
    files.iter().any(|f| f.name == BLOCK)
}

/// The routines of the memory that the new code calls, and the one with the last words.
const NEEDED: [&str; 5] = [
    "Native::Owning::InHeap::GrowingHeap::block_take",
    "Native::Owning::InHeap::GrowingHeap::block_give",
    "Native::Owning::InHeap::GrowingHeap::word",
    "Native::Owning::InHeap::GrowingHeap::set_word",
    "Errors::out_of_memory",
];

/// Those for items that are smaller than a `u64`, for each width that has blocks.
const SMALLER: [(&str, [&str; 4]); 3] = [
    ("use8", [
        "Native::Owning::InHeap::GrowingHeap::take_8",
        "Native::Owning::InHeap::GrowingHeap::give_8",
        "Native::Owning::InHeap::GrowingHeap::read_8",
        "Native::Owning::InHeap::GrowingHeap::write_8",
    ]),
    ("use16", [
        "Native::Owning::InHeap::GrowingHeap::take_16",
        "Native::Owning::InHeap::GrowingHeap::give_16",
        "Native::Owning::InHeap::GrowingHeap::read_16",
        "Native::Owning::InHeap::GrowingHeap::write_16",
    ]),
    ("use32", [
        "Native::Owning::InHeap::GrowingHeap::take_32",
        "Native::Owning::InHeap::GrowingHeap::give_32",
        "Native::Owning::InHeap::GrowingHeap::read_32",
        "Native::Owning::InHeap::GrowingHeap::write_32",
    ]),
];

const HERE: &str = "Native::Owning::InHeap";

/// The routines of a program, before and after the memory is there.
struct Steps {
    /// Those of the source, each after those that it calls, by their place in [`Code::called`]. The last one is `main`.
    olds: Vec<usize>,
    /// Which of them get the memory.
    changed: Vec<bool>,
    /// The routines of the memory, in the order of `growing_parts` and then `growing_items_of`.
    heap: Vec<usize>,
    /// Which of [`SMALLER`] there are.
    uses: Vec<bool>,
}

fn whole_def(questions: &Questions, code: &Code, stack: StackMode) -> String {
    format!("{rules}\n{}    // The program: all its routines, and what Linux lends it.
    fn whole → Native::Standalone {{ there.program(Native::routines(all), all.compiled(), {}) }}\n\n", routines(code), stack.written(), rules = questions.rules)
}

/// Compile a program that needs memory. `None` if it doesn't need any.
pub(super) fn make(build: Build<'_, '_>, function: &mut Compiled<'_>, code: &mut Code, files: Option<&with_files::Files>) -> io::Result<Option<Program>> {
    let Build { questions, client, main, shape, options } = build;
    let refuse = |why: &str| refusal(main, why);
    let Some(steps) = steps(questions, client, main, function, code, files)? else { return Ok(None) };
    questions.has_memory.set(true);
    if shape.lent.contains(&Lent::Memory) { return Err(refuse("it has a vector, which gets its memory from Linux by itself, and it takes `memory: &mut Growing` too. A program has one of these")) }
    let mut start = 9000;
    while code.called.iter().any(|c| c.number == Some(start)) { start += 1 }
    let entry = if files.is_some() { "file_entry.name" } else { "main::native.routine.name" };
    function.after += &definitions(&steps, shape, code, start, entry);
    questions.begin(client, natives(function, code))?;

    // The memory's own routines come first, then those of the program, and then the start.
    let needs = |c: usize, own: &[usize]| [&code.called[c].calls[..], own].concat();
    let smaller = SMALLER.iter().zip(&steps.uses).filter(|(_, used)| **used).flat_map(|(of, _)| &of.1);
    let callable: Vec<usize> = NEEDED[..4].iter().chain(smaller).map(|name| code.called.iter().position(|c| c.of.ends_with(name)).expect("asked for")).collect();
    let mut all = Vec::new();
    for &c in &steps.heap {
        let Called { of, number, calls, .. } = &code.called[c];
        all.push(Routine { name: of.clone(), part: code.part_at(c), about: format!("A part of the memory: `{of}`."), number: *number, calls: calls.clone(), ..Routine::default() });
    }
    for (k, &c) in steps.olds.iter().enumerate() {
        let Called { of, number, .. } = &code.called[c];
        let (part, calls, with) = if steps.changed[k] { (format!("new_{k}"), needs(c, &callable), " with the memory") } else { (code.part_at(c), needs(c, &[]), "") };
        all.push(Routine { name: of.clone(), part, about: format!("The code of `{of}`{with}."), number: *number, calls, ..Routine::default() });
    }
    let last_words = code.called.iter().position(|c| c.of.ends_with(NEEDED[4])).expect("asked for");
    all.push(Routine { name: "start".into(), part: "start_part".into(), about: "Where Linux starts the program.".into(), number: Some(start), calls: vec![*steps.olds.last().unwrap(), last_words], ..Routine::default() });
    for r in &mut all { r.name = questions.known(&r.name) }

    let exports = std::slice::from_ref(main);
    questions.front(client, code, &all)?;
    questions.compile(client, exports, code, all)?;

    let whole = whole_def(questions, code, options.stack);
    let emitted = program::emit_program(questions, client, main, &whole, options)?;
    let proof = proof(build, function, code, &steps, &emitted, files)?;
    build.finish(code, emitted, proof).map(Some)
}

/// Find all routines of the program, and which of them need the memory.
fn steps(questions: &Questions, client: &Client<'_>, main: &Export<'_>, function: &Compiled<'_>, code: &mut Code, files: Option<&with_files::Files>) -> io::Result<Option<Steps>> {
    let refuse = |why: &str| refusal(main, why);
    let before = code.called.len();
    let needed = natives_of(questions, client, code, &NEEDED).map_err(|e| refuse(&e))?;
    // A file program has already installed the wrapper that takes a single disk.
    let entry = if let Some(files) = files {
        files.start
    } else {
        code.called.push(Called { id: MAIN, name: format!("{}::native", function.name), of: function.path.clone(), number: function.number, is_on: false, calls: function.calls.clone(), direct_needs: vec![], leaves: false, enters: false });
        code.called.len() - 1
    };
    let (mut olds, mut heap) = (vec![], vec![]);
    code.reach(needed[4], &mut olds);
    code.reach(entry, &mut olds);
    let parts = |code: &Code, of: &[usize]| of.iter().map(|&c| code.part_at(c)).collect::<Vec<_>>().join(", ");
    let ask_bytes = |about: &str, declarations: &str| {
        let mut trial = ask(client, about, &questions.question(declarations))?;
        let last = trial.len() - 1;
        text(&mut trial, last).map_err(|e| refuse(&e))
    };
    let list = format!("    fn olds → List<Native::Part> {{ [{}] }}\n", parts(code, &olds));
    let uses: Vec<bool> = ask_bytes("find which items its blocks have", &format!("{list}    fn items → Nat {{ {HERE}::uses_outcome(olds) }}\n"))?.iter().map(|&used| used == 1).collect();
    if uses.len() != SMALLER.len() { return Err(refuse("the compiler gave no answer about its blocks")) }
    let smaller: Vec<&str> = SMALLER.iter().zip(&uses).filter(|(_, used)| **used).flat_map(|(of, _)| of.1).collect();
    let smaller = if smaller.is_empty() { vec![] } else { natives_of(questions, client, code, &smaller).map_err(|e| refuse(&e))? };
    for &c in needed[..4].iter().chain(&smaller) { code.reach(c, &mut heap) }
    let answer = ask_bytes("find who needs the memory", &format!("{list}{}    fn state → Nat {{ {HERE}::steps_outcome(uses, {HERE}::plans_of(olds), olds, [{}]) }}\n", written(&uses), parts(code, &heap)))?;
    let (states, places) = answer.split_at_checked(olds.len()).ok_or_else(|| refuse("the compiler gave no answer about its memory"))?;
    if let Some(k) = states.iter().position(|&state| state > 1) {
        // The last one is `main`, which has a name of its own here.
        let name = if k + 1 == olds.len() { main.name } else { short(&code.called[olds[k]].of).split('<').next().unwrap() };
        // The reader follows each block, so the second one is a mistake of ours.
        return Err(refuse(&format!("`{name}` does something with a vector that the step for the memory doesn't take. That is a gap in Heather, and worth an issue")))
    }
    // It imports vectors and has none. Then it is built like any other, without what was asked for here.
    if states.iter().all(|&state| state == 0) { code.called.truncate(before); return Ok(None) }
    if let Some(&c) = olds.iter().find(|c| heap.contains(c)) { return Err(refuse(&format!("it has a vector, and it uses `{}` of the memory itself", short(&code.called[c].of)))) }
    let order: Vec<_> = places.iter().filter_map(|&at| heap.get(usize::from(at)).copied()).collect();
    if order.len() != places.len() || order.len() != heap.len() { return Err(refuse("the memory's own routines are others than the compiler expects")) }
    Ok(Some(Steps { olds, changed: states.iter().map(|&state| state == 1).collect(), heap: order, uses }))
}

/// Which items the blocks have beside `u64`, for the proof.
fn written(uses: &[bool]) -> String {
    let names: Vec<_> = SMALLER.iter().zip(uses).map(|(of, used)| format!("{}: {used}", of.0)).collect();
    format!("    // Which items its blocks have beside `u64`.\n    fn uses → {HERE}::Uses {{ {HERE}::Uses {{ {} }} }}\n\n", names.join(", "))
}

/// The native code of these functions, by its place in [`Code::called`].
pub(super) fn natives_of(questions: &Questions, client: &Client<'_>, code: &mut Code, names: &[&str]) -> Result<Vec<usize>, String> {
    let asked: String = names.iter().enumerate().map(|(i, f)| format!("    fn needed_{i} → Native::NativeCode(_, _) {{ {f}::native }}\n")).collect();
    let mut trial = ask(client, "find what the memory needs", &questions.question(&asked)).map_err(|e| e.to_string())?;
    (0..names.len()).map(|i| {
        let idx = trial.find(&format!("Proof::needed_{i}")).ok_or("the memory's own routines aren't there")?;
        let id = trial.body(idx).and_then(|body| match &**body { Node::Const(id, _) => Some(*id), _ => None });
        let (id, name) = id.and_then(|id| { let symbol = trial.import(id)?; Some((id, format!("{}::{}", symbol.module, symbol.name))) }).ok_or("the memory's own routines aren't there")?;
        let of = name.strip_suffix("::native").unwrap_or(&name).to_owned();
        code.callee(&mut trial, Need { id, name, of }).ok_or_else(|| "the memory's own routines aren't code".to_owned())
    }).collect()
}

impl Code {
    /// This native code and all that it calls, each after what it calls itself.
    pub(super) fn reach(&self, c: usize, found: &mut Vec<usize>) {
        if found.contains(&c) { return }
        for &d in &self.called[c].calls { self.reach(d, found) }
        found.push(c);
    }
}

/// The old program, what becomes of its routines, and where the new one starts.
fn definitions(steps: &Steps, shape: &Shape, code: &Code, start: u64, entry: &str) -> String {
    let parts: Vec<_> = steps.olds.iter().map(|&c| code.part_at(c)).collect();
    let news: String = parts.iter().enumerate().filter(|&(k, _)| steps.changed[k])
        .map(|(k, part)| format!("    fn new_{k} → Native::Part {{ {HERE}::new_part_of(uses, plans, {part}, Refl()) }}\n\n")).collect();
    let lent: Vec<_> = shape.lent.iter().map(|k| k.written()).collect();
    let errors = shape.lent.iter().position(|k| *k == Lent::Errors).expect("a program with memory is lent the errors");
    format!("    // The routines of the source. There are blocks in their code, and no memory.
    fn olds → List<Native::Part> {{ [{}] }}

{}    // Which of them need the memory. That is only a proposal, and the step says whether it is good.
    fn plans → {HERE}::Plans {{ {HERE}::plans_of(olds) }}

    // These are what the step makes of those that do.
{news}    // Where the program starts: the new `main` gets the memory, and all else that Linux lends.
    fn there → {HERE}::MainOn {{ {HERE}::MainOn::mk({}, {start}, {}, [{}], {errors}, uses) }}

    fn start_part → Native::Part {{ there.part(Refl()) }}\n\n", parts.join(", "), written(&steps.uses), entry, shape.room(), lent.join(", "))
}

/// The module that says what the file is.
fn proof(build: Build<'_, '_>, main: &Compiled<'_>, code: &Code, steps: &Steps, emitted: &program::Emitted, files: Option<&with_files::Files>) -> io::Result<String> {
    let Build { questions, shape, options, .. } = build;
    let whole = format!("{}{}", questions.natives.borrow(), whole_def(questions, code, options.stack));
    let source = if let Some(files) = files {
        files.proof(main, shape, code, "olds", &steps.olds)?
    } else {
        program::said_of(main, shape, "old", "source", "source_does")
    };
    let place = |part: &str, number: Option<u64>| code.routines.iter().position(|r| r.part == part || number.is_some() && r.number == number).expect("compiled");
    let at = |c: usize| place(&code.part_at(c), code.called[c].number);
    let numbers = |of: &[usize]| format!("{:?}", of.iter().map(|&c| at(c)).collect::<Vec<_>>());
    let forall2 = |of: Vec<String>| format!("{}Triv{}", of.iter().map(|x| format!("⟨{x}, ")).collect::<String>(), "⟩".repeat(of.len()));
    let (heap, items) = steps.heap.split_at(steps.heap.len() - 4 * steps.uses.iter().filter(|used| **used).count());
    let there = |of: &[usize]| forall2(of.iter().map(|_| "Refl()".into()).collect());
    let stepped = forall2((0..steps.olds.len()).map(|k| format!("stepped_{k}")).collect());
    let each_step: String = steps.olds.iter().enumerate().map(|(k, &c)| format!("    theorem stepped_{k}: {HERE}::Stepped(uses, plans, Native::routines(all), {}, {}) {{ ⟨Refl(), Refl()⟩ }}\n\n", code.part_at(c), at(c))).collect();
    let last_words = code.called.iter().position(|c| c.of.ends_with(NEEDED[4])).expect("asked for");
    let mut last_calls = vec![];
    code.reach(last_words, &mut last_calls);
    let old_program = if files.is_some() { "memory_program" } else { "program" };
    let prefix = if files.is_some() { "memory_called" } else { "called" };
    let links: String = steps.olds.iter().filter(|k| files.is_none() || last_calls.contains(k)).map(|&k| {
        let Called { name, calls, leaves, enters, .. } = &code.called[k];
        let needs = if *leaves { "Refl()".into() } else if *enters { format!("(Refl(), called_{})", calls[0]) } else { linked(calls) };
        let needs = needs.replace("called_", &format!("{prefix}_"));
        format!("    theorem {prefix}_{k}: Native::LinkedCode(_, _, {name}, {old_program}) {{ Native::link({name}, {old_program}, Refl(), {needs}) }}\n\n")
    }).collect();
    let (each, made) = made(code, true);
    // With only an output, the promise is one in the words of the source.
    let (says, kept) = if let Some(files) = files {
        let at = files.disk_at;
        let f = "Native::Owning::InFiles";
        (format!("{f}::promise_on_linux(there, olds, main::native.routine.name, {at}, source, words, o, r)"),
            format!("{f}::keeps_with_files_on_linux(all.compiled(), file_tests, tests, source, source_does, main = main::native.routine.name, disk_at = {at})"))
    } else if shape.lent[..] == [Lent::Output, Lent::Errors] {
        (format!("AllOrOutOfMemory({HERE}::told(source(words, o)), {HERE}::told_on(r), {HERE}::LinuxShort(there, olds, words, o, {HERE}::linux_on(r)))"),
            format!("whole.keeps_less({HERE}::keeps_on_linux(all.compiled(), tests, source, source_does), λ words o r kept => {HERE}::all_or_refused(source(words, o), _, r, kept))"))
    } else {
        (format!("{HERE}::EndsOn(there, olds, words, o, Inl(source(words, o)), r)"), format!("{HERE}::keeps_on_linux(all.compiled(), tests, source, source_does)"))
    };
    let tail = program::proof_tail(questions, emitted, options, true);
    let res_proof = questions.resource_proof.borrow();
    Ok(format!("// `heather build` wrote this together with a program. It says what that file is, and
// `heather check` proves it again.
{}
namespace Proof {{
{whole}{res_proof}    // # What the source says
    // It is a program too, for which there is always memory.
    fn old → Native::Standalone {{ there.old(olds, all.compiled()) }}

    fn {old_program} → Native::Program {{ Native::program_of(olds) }}

{links}{source}
    // # What the program does
    // Each routine is there, with the memory if it needs it.
{each_step}    theorem link_cert: {HERE}::LinkCert(uses, plans, olds, Native::routines(all)) {{
        {HERE}::LinkCert::mk({}, {}, {}, {}, {}, {stepped})
    }}

    theorem program_wf: {HERE}::ProgramWF(plans, olds, Native::routines(all)) {{
        {HERE}::ProgramWF::mk(Refl(), Refl(), Refl(), Refl(), Refl())
    }}

    theorem entry_config: {HERE}::EntryConfig(there, plans, olds, Native::routines(all)) {{
        {HERE}::EntryConfig::mk(Refl(), {}, Refl(), Refl(), Refl(), {prefix}_{last_words}, Refl())
    }}

    theorem tests: {HERE}::OnLinux(there, plans, olds, Native::routines(all)) {{
        {HERE}::OnLinux::mk(link_cert, program_wf, entry_config)
    }}

    // **It does what the source says, or Linux gave no more memory.** Then it stopped early: what it had written is a beginning of that,
    // and after it come `out of memory` and the status 71. `r` is the status, the memory and the things of the program at its end.
    fn promise → whole.Promise() {{ λ words o r => {says} }}

    theorem keeps: whole.Keeps(promise) {{ {kept} }}

    // The compiler makes this code.
{each}    // `whole.code` is `all.compiled()`. Said by itself, nothing begins to work out what the tests give.
    theorem tested(ok: whole.code.ok = true): all.compiled().ok = true {{ ok }}

    theorem right: whole.Right() {{ λ ok => Native::pieces_compile(rules, all, {made}, tested(ok)) }}

{tail}}}
", questions.head, numbers(heap), there(heap), numbers(items), there(items), numbers(&steps.olds), place("start_part", None)))
}
