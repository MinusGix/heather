//! A program with a vector gets its memory from Linux, and its source says nothing about that.
//!
//! In the code that the reader makes of such a program there are blocks, and nobody says where they lie. Here each routine
//! that needs it gets the memory (`new_part_of` in lib/native/owning/program_on_linux.hthr), and the program starts with
//! it. The proof says: it does what `main` says, or Linux gave no more memory, and then it says `out of memory`.
use super::{program::{Lent, Program, Shape}, *};

/// What such a program is made with, and what the proof is about.
pub(super) const MEMORY: [&[&str]; 3] = [&["native", "blocks"], &["native", "owning", "program_on_linux"], &["native", "owning", "asked"]];

/// The file of the library that a function needs for a block.
const BLOCK: &[&str] = &["std", "memory", "block"];

/// Whether the files of a program have blocks. If they do, the program can still do without.
pub(super) fn has_blocks(roots: &files::Roots, main: &Export<'_>) -> bool {
    let name = BLOCK.join("::");
    files::discover_all(&[main.entry.as_path()], roots.clone()).is_ok_and(|files| files.iter().any(|f| f.name == name))
}

/// The routines of the memory that the new code calls, and the one with the last words.
const NEEDED: [&str; 5] = ["growing_block_take", "growing_block_give", "growing_word", "growing_set_word", "Errors::out_of_memory"];

/// Whether it runs out could depend on where its arguments lie, as far as anybody has proved.
pub(super) const NO_ARGS: &str = "a program with a vector can't take the arguments of the command line yet. It can read an input";

const HERE: &str = "Native::Owning::InHeap";

/// The routines of a program, before and after the memory is there.
struct Steps {
    /// Those of the source, each after those that it calls, by their place in [`Code::called`]. The last one is `main`.
    olds: Vec<usize>,
    /// Which of them get the memory.
    changed: Vec<bool>,
    /// The routines of the memory, in the order of `growing_parts`.
    heap: Vec<usize>,
}

/// Compile a program that needs memory. `None` if it doesn't need any.
pub(super) fn make(questions: &Questions, client: &Client<'_>, main: &Export<'_>, function: &mut Compiled<'_>, shape: &Shape, code: &mut Code) -> io::Result<Option<Program>> {
    let refuse = |why: &str| refusal(main, why);
    let Some(steps) = steps(questions, client, main, function, code)? else { return Ok(None) };
    if shape.lent.contains(&Lent::Memory) { return Err(refuse("it has a vector, which gets its memory from Linux by itself, and it takes `memory: &mut Growing` too. A program has one of these")) }
    if shape.args.is_some() { return Err(refuse(NO_ARGS)) }
    let mut start = 9000;
    while code.called.iter().any(|c| c.number == Some(start)) { start += 1 }
    function.after = definitions(&steps, shape, code, start);

    // The memory's own routines come first, then those of the program, and then the start.
    let needs = |c: usize, own: &[usize]| [&code.called[c].calls[..], own].concat();
    let callable: Vec<usize> = NEEDED[..4].iter().map(|name| code.called.iter().position(|c| short(c.of.as_str()) == *name).expect("asked for")).collect();
    let mut all = Vec::new();
    for &c in &steps.heap {
        let Called { of, number, calls, .. } = &code.called[c];
        all.push(Routine { name: of.clone(), part: code.called[c].part(), about: format!("A part of the memory: `{of}`."), number: *number, calls: calls.clone(), ..Routine::default() });
    }
    for (k, &c) in steps.olds.iter().enumerate() {
        let Called { of, number, .. } = &code.called[c];
        let (part, calls, with) = if steps.changed[k] { (format!("new_{k}"), needs(c, &callable), " with the memory") } else { (code.called[c].part(), needs(c, &[]), "") };
        all.push(Routine { name: of.clone(), part, about: format!("The code of `{of}`{with}."), number: *number, calls, ..Routine::default() });
    }
    let last_words = code.called.iter().position(|c| c.of.ends_with(NEEDED[4])).expect("asked for");
    all.push(Routine { name: "start".into(), part: "start_part".into(), about: "Where Linux starts the program.".into(), number: Some(start), calls: vec![*steps.olds.last().unwrap(), last_words], ..Routine::default() });
    for r in &mut all { r.name = questions.known(&r.name) }

    let exports = std::slice::from_ref(main);
    let functions = std::slice::from_ref(&*function);
    questions.front(client, functions, code, &mut all)?;
    let (callers, others) = all.into_iter().partition(|r| r.front || !r.calls.is_empty());
    questions.compile(client, exports, functions, code, others)?;
    for r in callers { questions.compile(client, exports, functions, code, vec![r])? }

    let whole = format!("{rules}\n{}    // The program: all its routines, and what Linux lends it.
    fn whole → Native::Standalone {{ there.program(Native::routines(all), all.compiled) }}\n\n", routines(functions, code), rules = questions.rules);
    let mut trial = ask(client, "compile the program", &questions.question(&format!("{whole}    fn outcome → Nat {{ whole.outcome }}\n")))?;
    let last = trial.len() - 1;
    let file = match &text(&mut trial, last).map_err(|e| refuse(&e))?[..] {
        [1, file @ ..] if !file.is_empty() => file.to_vec(),
        [1, ..] | [0] => return Err(refuse("a file can't hold it: it is too large")),
        [0, why @ ..] => return Err(refuse(&String::from_utf8_lossy(why))),
        _ => return Err(refuse("the compiler gave no answer")),
    };
    let proof = proof(&questions.head, &whole, function, shape, code, &steps, start, &file);
    ask(client, "check the proof", &proof).map_err(|e| code.unproved(questions, exports, &e))?;
    Ok(Some(Program { file, proof: questions.alone(proof) }))
}

/// Find all routines of the program, and which of them need the memory.
fn steps(questions: &Questions, client: &Client<'_>, main: &Export<'_>, function: &Compiled<'_>, code: &mut Code) -> io::Result<Option<Steps>> {
    let refuse = |why: &str| refusal(main, why);
    let asked: String = NEEDED.iter().enumerate().map(|(i, f)| format!("    fn needed_{i} → Native::NativeCode(_, {f}) {{ {f}::native }}\n")).collect();
    let mut trial = ask(client, "find what the memory needs", &questions.question(&asked))?;
    let first = trial.len() - NEEDED.len();
    let mut needed = vec![];
    for i in 0..NEEDED.len() {
        let name = trial.body(first + i).and_then(|body| match &**body { Node::Const(id, _) => Some(*id), _ => None });
        let of = name.and_then(|id| { let symbol = trial.import(id)?; Some((id, format!("{}::{}", symbol.module, symbol.name))) });
        let (id, name) = of.ok_or_else(|| refuse("the memory's own routines aren't there"))?;
        let of = name.strip_suffix("::native").unwrap_or(&name).to_owned();
        needed.push(code.callee(&mut trial, Need { id, name, of }).ok_or_else(|| refuse("the memory's own routines aren't code"))?);
    }
    // `main` is one of the old routines, too.
    let number = function.number;
    code.called.push(Called { id: MAIN, name: format!("{}::native", function.name), of: function.path.clone(), number, calls: function.calls.clone(), leaves: false, enters: false });
    let (mut olds, mut heap) = (vec![], vec![]);
    for &c in &needed[..4] { code.reach(c, &mut heap) }
    code.reach(needed[4], &mut olds);
    code.reach(code.called.len() - 1, &mut olds);
    if let Some(&c) = olds.iter().find(|c| heap.contains(c)) { return Err(refuse(&format!("it has a vector, and it uses `{}` of the memory itself", short(&code.called[c].of)))) }

    let parts = |of: &[usize]| of.iter().map(|&c| code.called[c].part()).collect::<Vec<_>>().join(", ");
    let mut trial = ask(client, "find who needs the memory", &questions.question(&format!("{}    fn olds → List<Native::Part> {{ [{}] }}\n    fn state → Nat {{ {HERE}::steps_outcome({HERE}::plans_of(olds), olds, [{}]) }}\n", natives(function, code), parts(&olds), parts(&heap))))?;
    let last = trial.len() - 1;
    let answer = text(&mut trial, last).map_err(|e| refuse(&e))?;
    let (states, places) = answer.split_at_checked(olds.len()).ok_or_else(|| refuse("the compiler gave no answer about its memory"))?;
    if let Some(k) = states.iter().position(|&state| state == 2) {
        // The last one is `main`, which has a name of its own here.
        let name = if k + 1 == olds.len() { main.name } else { short(&code.called[olds[k]].of) };
        return Err(refuse(&format!("`{name}` uses a vector again after it was changed, or handed on. Its places in memory have one owner, and after a `push` the old vector isn't there any more.\nUse it before that, or keep what you need of it, such as its length")))
    }
    if states.iter().all(|&state| state == 0) { return Ok(None) }
    let order: Vec<_> = places.iter().filter_map(|&at| heap.get(usize::from(at)).copied()).collect();
    if order.len() != places.len() || order.len() != heap.len() { return Err(refuse("the memory's own routines are others than the compiler expects")) }
    Ok(Some(Steps { olds, changed: states.iter().map(|&state| state == 1).collect(), heap: order }))
}

impl Code {
    /// This native code and all that it calls, each after what it calls itself.
    fn reach(&self, c: usize, found: &mut Vec<usize>) {
        if found.contains(&c) { return }
        for &d in &self.called[c].calls { self.reach(d, found) }
        found.push(c);
    }
}

/// The old program, what becomes of its routines, and where the new one starts.
fn definitions(steps: &Steps, shape: &Shape, code: &Code, start: u64) -> String {
    let parts: Vec<_> = steps.olds.iter().map(|&c| code.called[c].part()).collect();
    let news: String = parts.iter().enumerate().filter(|&(k, _)| steps.changed[k])
        .map(|(k, part)| format!("    fn new_{k} → Native::Part {{ {HERE}::new_part_of(plans, {part}, Refl()) }}\n\n")).collect();
    let lent: Vec<_> = shape.lent.iter().map(|k| k.written()).collect();
    let errors = shape.lent.iter().position(|k| *k == Lent::Errors).expect("a program with memory is lent the errors");
    format!("    // The routines of the source. There are blocks in their code, and no memory.
    fn olds → List<Native::Part> {{ [{}] }}

    // Which of them need the memory. That is only a proposal, and the step says whether it is good.
    fn plans → {HERE}::Plans() {{ {HERE}::plans_of(olds) }}

    // These are what the step makes of those that do.
{news}    // Where the program starts: the new `main` gets the memory, and all else that Linux lends.
    fn there → {HERE}::Main_on {{ {HERE}::Main_on::mk({}, {start}, {}, [{}], {errors}) }}

    fn start_part → Native::Part {{ there.part(Refl()) }}\n\n", parts.join(", "), format_args!("main::native.routine.name"), shape.room(), lent.join(", "))
}

/// The module that says what the file is.
#[allow(clippy::too_many_arguments)]
fn proof(head: &str, whole: &str, main: &Compiled<'_>, shape: &Shape, code: &Code, steps: &Steps, start: u64, file: &[u8]) -> String {
    let place = |part: &str, number: Option<u64>| code.routines.iter().position(|r| r.part == part || number.is_some() && r.number == number).expect("compiled");
    let at = |c: usize| place(&code.called[c].part(), code.called[c].number);
    let numbers = |of: &[usize]| format!("{:?}", of.iter().map(|&c| at(c)).collect::<Vec<_>>());
    let tuple = |of: Vec<String>| format!("{}(){}", of.iter().map(|x| format!("({x}, ")).collect::<String>(), ")".repeat(of.len()));
    let there = tuple(steps.heap.iter().map(|_| "Refl()".into()).collect());
    let stepped = tuple((0..steps.olds.len()).map(|k| format!("stepped_{k}")).collect());
    let each_step: String = steps.olds.iter().enumerate().map(|(k, &c)| format!("    theorem stepped_{k}: {HERE}::Stepped(plans, Native::routines(all), {}, {}) {{ ⟨Refl(), Refl()⟩ }}\n\n", code.called[c].part(), at(c))).collect();
    let links: String = steps.olds.iter().map(|&k| {
        let Called { name, calls, leaves, enters, .. } = &code.called[k];
        let needs = if *leaves { "Refl()".into() } else if *enters { format!("(Refl(), called_{})", calls[0]) } else { linked(calls) };
        format!("    theorem called_{k}: Native::LinkedCode(_, _, {name}, program) {{ Native::link({name}, program, Refl(), {needs}) }}\n\n")
    }).collect();
    let last_words = code.called.iter().position(|c| c.of.ends_with(NEEDED[4])).expect("asked for");
    let old = steps.olds.last().unwrap();
    let (says, ran) = shape.old_main(&format!("Native::runs(main::native, program, called_{old})"));
    let (each, made) = made(code, true);
    let promise = if shape.lent[..] == [Lent::Output, Lent::Errors] {
        format!("
    // **In the words of the source:** the output and the errors are as `main` says, and so is the status. Or `main` printed a beginning
    // of that, then came the line `out of memory`, the status is 71, and Linux had refused to give more.
    theorem promise(args: List<List<u8>>, o: x86::Thread::Proceeds::World): AllOrOutOfMemory({HERE}::told(says.main(o)), {HERE}::told_on(main(args, o)), ∃ n: u64, Linux_refused({HERE}::memory_of(o), n)) {{ {HERE}::all_or_refused(says.main(o), {HERE}::memory_of(o), main(args, o), ends(args, o)) }}
")
    } else { String::new() };
    let _ = (main, start);
    format!("// `heather build` wrote this together with a program. It says what that file is, and
// `heather check` proves it again.
{head}
namespace Proof {{
{whole}    // # What the source says
    fn program → Native::Program() {{ Native::program_of(olds) }}

{links}    // What `main` does with the things of the program, if there is always memory.
    fn says → {HERE}::Says(there, olds) {{
        {HERE}::Says::mk(Refl(), λ o => {says}, {ran})
    }}

    // # What the program does
    // Each routine is there, with the memory if it needs it.
{each_step}    theorem tests: {HERE}::On_linux(there, plans, olds, Native::routines(all)) {{
        {HERE}::On_linux::mk({}, {there}, {}, {stepped}, Refl(), {}, Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), called_{last_words}, Refl())
    }}

    // The status, the memory and the things of the program, as they are at its end.
    fn main → whole.Main {{ {HERE}::main_on_linux(all.compiled, tests, says) }}

    // **It is what the source says, or Linux gave no more memory.** Then the program stopped early, with the line `out of memory`.
    theorem ends(args: List<List<u8>>, o: x86::Thread::Proceeds::World): {HERE}::Ends_on(there.ks, there.at_, {HERE}::memory_of(o), Inl(says.main(o)), main(args, o)) {{ {HERE}::main_on_linux_ends(all.compiled, tests, says, args, o) }}
{promise}
    theorem does: whole.Does(main) {{ {HERE}::does_on_linux(all.compiled, tests, says) }}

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
", numbers(&steps.heap), numbers(&steps.olds), place("start_part", None), literal(file))
}
