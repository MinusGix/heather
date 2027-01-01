//! Eliminate independent file channels before assigning storage to blocks.
//! The original program links against exactly the channel specifications.
//! Each step, including placement of the start routine, is checked in Heather.
use super::{program::{Build, Program, Shape}, *};

pub(super) const FILES: [&[&str]; 4] = [
    &["std", "world", "split_disk"], &["native", "channels"],
    &["native", "owning", "program_with_files"], &["native", "owning", "asked_files"],
];
const HERE: &str = "Native::Owning::InFiles";

pub(super) fn requested(imports: &[String]) -> bool {
    imports.iter().any(|m| m == "native::owning::asked_files")
}

/// A registered channel forwarder needs one HasForeign witness directly.
/// Ordinary NativeOn code instead has a list of linked callees.
fn forward(trial: &Elaborated<'_>, body: &Expr) -> Option<u64> {
    let (head, args) = body.spine();
    let Node::Const(id, _) = &**head else { return None };
    let item = trial.import(*id)?;
    if item.name == "Native::NativeCodeOn::forward_foreign" {
        let &Node::NatLit(n @ 40..=47) = &**args.get(2)? else { return None };
        return Some(n)
    }
    // Imported native registrations can already be reduced to their
    // constructor. Its needs field then takes the environment and program.
    let Node::Lam(_, p) = &**args.get(NEEDS_ON)? else { return None };
    let Node::Lam(_, need) = &**p else { return None };
    let Node::Const(id, _) = &**need.spine().0 else { return None };
    if trial.import(*id)?.name != "Native::HasForeign" { return None }
    number(body).filter(|n| (40..=47).contains(n))
}

pub(super) fn callees(trial: &mut Elaborated<'_>, code: &mut Code, body: &Expr) -> Result<Vec<usize>, String> {
    let needs = parse_needs(trial, body, NEEDS_ON, true)
        .ok_or("cannot read the dependencies of a file routine")?;
    needs.into_iter().map(|need| {
        let ParsedNeed::Native { id, name, of, is_on } = need else {
            return Err("a standalone program cannot call an extern C function".into())
        };
        if let Some(at) = code.called.iter().position(|c| c.id == id) { return Ok(at) }
        if !is_on {
            return code.callee(trial, Need { id, name, of }).ok_or_else(|| "cannot read a native dependency".into())
        }
        let value = trial.imported_value(id, &mut Fuel::new(STEPS))
            .map_err(|_| format!("cannot read the file routine {name}"))?;
        let channel = forward(trial, &value);
        let calls = if channel.is_some() { Vec::new() } else {
            callees(trial, code, &value).map_err(|e| format!("{name} calls code that cannot be linked. {e}"))?
        };
        let direct_needs = calls.iter().map(|&c| DirectNeed::Called(c)).collect();
        code.called.push(Called {
            id, name, of, number: channel.or_else(|| number(&value)), is_on, calls, direct_needs,
            leaves: channel.is_some(), enters: false,
        });
        Ok(code.called.len() - 1)
    }).collect()
}

pub(super) struct Files {
    /// The indices before this one are the routines of the source, main last.
    pub start: usize,
    pub disk_at: usize,
}

/// Ask about direct uses once, then propagate them from callee to caller.
/// The final query checks this proposal against the actual code. A bad
/// proposal can cause a refusal but cannot change the certified program.
fn plan(questions: &Questions, client: &Client<'_>, main: &Export<'_>, code: &Code) -> io::Result<(String, Vec<bool>)> {
    let parts: Vec<_> = code.called.iter().map(Called::part).collect();
    let olds = format!("    fn file_olds → List<Native::Part> {{ [{}] }}\n\n", parts.join(", "));
    let query = |what: &str, definitions: &str, term: &str| {
        let body = format!("{olds}{definitions}    fn state → Nat {{ {HERE}::{term} }}\n");
        let mut trial = ask(client, what, &questions.question(&body))?;
        let last = trial.len() - 1;
        let bytes = text(&mut trial, last).map_err(|e| refusal(main, &e))?;
        if bytes.len() != parts.len() { return Err(refusal(main, "the compiler gave no answer about its files")) }
        Ok(bytes)
    };
    let mut changed = query("find direct file operations", "", "direct_uses(file_olds)")?;
    for (k, c) in code.called.iter().enumerate() {
        if c.calls.iter().any(|&i| changed[i] != 0) { changed[k] = 1 }
    }
    let names = parts.iter().zip(&changed).filter(|&(_, &b)| b != 0)
        .map(|(p, _)| format!("{p}.f.name")).collect::<Vec<_>>().join(", ");
    let plans = format!("    fn file_plans → {HERE}::FilePlans {{ {HERE}::planned_names([{names}]) }}\n\n");
    let made = query("lower the file channels", &plans, "steps_outcome(file_plans, file_olds)")?;
    if let Some(k) = made.iter().position(|&b| b > 1) {
        let name = questions.known(&code.called[k].of);
        return Err(refusal(main, &format!("the file pass cannot lower `{name}`. A pool, file channel or block of handles must have a single owner on each path")))
    }
    Ok((olds + &plans, made.iter().map(|&b| b == 1).collect()))
}

pub(super) fn make(
    build: Build<'_, '_>, function: &mut Compiled<'_>, code: &mut Code, disk_at: usize, blocks: bool,
) -> io::Result<Program> {
    let Build { questions, client, main, shape, options } = build;
    code.called.push(Called {
        id: MAIN, name: "main::native".into(), of: function.path.clone(), number: function.number,
        is_on: true, calls: function.calls.clone(), direct_needs: vec![], leaves: false, enters: false,
    });
    let (mut definitions, changed) = plan(questions, client, main, code)?;
    let files = Files { start: code.called.len(), disk_at };
    for (k, c) in code.called.iter().enumerate() {
        let part = c.part();
        if changed[k] {
            definitions += &format!("    fn file_{k} → Native::Part {{ {HERE}::new_file_part({HERE}::bounded(file_plans), {part}, Refl()) }}\n\n");
            code.file_parts.push(format!("file_{k}"));
        } else {
            code.file_parts.push(part);
        }
    }
    let mut start = 9000;
    while code.called.iter().any(|c| c.number == Some(start)) { start += 1 }
    let ks = shape.lent.iter().map(|k| k.written()).collect::<Vec<_>>().join(", ");
    definitions += &format!("    fn file_entry → {HERE}::MainFiles {{ {HERE}::MainFiles::mk(main::native.routine.name, {start}, {}, [{ks}], {disk_at}, {}) }}

    fn file_start → Native::Part {{ file_entry.part(Refl()) }}

", shape.room(), shape.status);
    code.called.push(Called {
        id: MAIN, name: "file_start".into(), of: "file_start".into(), number: Some(start),
        is_on: false, calls: vec![files.start - 1], direct_needs: vec![], leaves: false, enters: false,
    });
    code.file_parts.push("file_start".into());
    function.after = definitions;
    questions.begin(client, natives(function, code))?;

    if blocks && let Some(program) = with_memory::make(build, function, code, Some(&files))? {
        return Ok(program)
    }

    let all = code.called.iter().enumerate().map(|(i, c)| Routine {
        name: questions.known(&c.of), part: code.part_at(i), number: c.number, calls: c.calls.clone(),
        about: if i == files.start { "The disk entry point.".into() } else { format!("The code of `{}`.", c.of) },
        ..Routine::default()
    }).collect::<Vec<_>>();
    let exports = std::slice::from_ref(main);
    questions.front(client, code, &all)?;
    questions.compile(client, exports, code, all)?;
    let whole = format!("{}\n{}    fn whole → Native::Standalone {{ file_entry.program(Native::routines(all), all.compiled(), {}) }}\n\n",
        questions.rules, routines(code), options.stack.written());
    let emitted = program::emit_program(questions, client, main, &whole, options)?;
    let order: Vec<_> = (0..=files.start).collect();
    let source = files.proof(function, shape, code, "Native::routines(all)", &order)?;
    let (each, made) = made(code, true);
    let tail = program::proof_tail(questions, &emitted, options, true);
    let proof = format!("// The source, the file pass and the compiled standalone program.
{}
namespace Proof {{
{}{whole}{}{source}
    fn promise → whole.Promise() {{ file_entry.promise(source) }}

    theorem keeps: whole.Keeps(promise) {{ {HERE}::keeps_with_files(all.compiled(), file_tests, source, source_does) }}

{each}    theorem tested(ok: whole.code.ok = true): all.compiled().ok = true {{ ok }}

    theorem right: whole.Right() {{ λ ok => Native::pieces_compile(rules, all, {made}, tested(ok)) }}

{tail}}}
", questions.head, questions.natives.borrow(), questions.resource_proof.borrow());
    build.finish(code, emitted, proof)
}

impl Files {
    /// Prove that the source links and that each part occurs in the next
    /// program. The latter can be the input to the ordinary heap pass.
    pub fn proof(&self, main: &Compiled<'_>, shape: &Shape, code: &Code, parts: &str, order: &[usize]) -> io::Result<String> {
        let at = |c: usize| order.iter().position(|&x| x == c)
            .ok_or_else(|| io::Error::other("a lowered file routine is missing from the program"));
        let places = (0..self.start).map(at).collect::<io::Result<Vec<_>>>()?;
        let mut links = String::new();
        let mut steps = String::new();
        let mut all = String::new();
        for (k, &i) in places.iter().enumerate() {
            let c = &code.called[k];
            let name = &c.name;
            if k + 1 != self.start {
                if c.is_on {
                    let needs = if c.leaves {
                        "Native::HasForeign::mk(Refl(), Refl(), Refl(), Refl())".into()
                    } else {
                        linked(&c.calls)
                    };
                    links += &format!("    theorem called_{k}: Native::LinkedCodeOn(_, _, {name}, foreign, program) {{ Native::link_on({name}, foreign, program, Refl(), {needs}) }}\n\n");
                } else {
                    let needs = if c.leaves { "Refl()".into() } else if c.enters { format!("(Refl(), called_{})", c.calls[0]) } else { linked(&c.calls) };
                    links += &format!("    theorem called_{k}: Native::LinkedCode(_, _, {name}, program) {{ Native::link({name}, program, Refl(), {needs}) }}\n\n");
                }
            }
            steps += &format!("    theorem file_step_{k}: {HERE}::Stepped({HERE}::bounded(file_plans), {parts}, {}, {i}) {{ ⟨Refl(), Refl()⟩ }}\n\n", c.part());
            all += &format!("⟨file_step_{k}, ");
        }
        all += &format!("Triv{}", "⟩".repeat(places.len()));
        let source = program::said_of(main, shape, "file_entry", "source", "source_does");
        Ok(format!("    fn foreign → Native::Foreign {{ Native::channel_foreign }}

    fn program → Native::Program {{ Native::program_of(file_olds) }}

{links}{source}
{steps}    theorem file_links: {HERE}::Linked(file_plans, file_olds, {parts}) {{
        {HERE}::Linked::mk({places:?}, {all}, Refl(),
            {HERE}::Reserved::mk(Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl(), Refl()), Refl())
    }}

    theorem file_tests: {HERE}::OnFiles(file_entry, file_plans, file_olds, {parts}) {{
        {HERE}::OnFiles::mk(file_links, Refl(), Refl(), Refl(), Refl(), Refl(), {}, Refl())
    }}
", at(self.start)?))
    }
}

