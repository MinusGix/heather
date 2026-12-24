//! A program that Linux starts, from a function `main`. No linker takes part, and the proof is
//! about the whole program (`Standalone` in lib/native/whole.hthr).
use super::*;

const PROGRAM: [&[&str]; 3] = [&["native", "lent"], &["native", "sending"], &["native", "whole"]];

/// What a program can lend its `main`.
#[derive(Clone, Copy, PartialEq)]
enum Lent { Output, Errors }

impl Lent {
    /// What a parameter is lent, as in `out: &mut Output`.
    fn of(param: &str) -> Option<Self> {
        let ty = param.split_once(": ")?.1.strip_prefix("&mut ")?;
        [Self::Output, Self::Errors].into_iter().find(|k| short(ty) == k.names().0)
    }
    /// Its type, and what Heather calls it elsewhere.
    fn names(self) -> (&'static str, &'static str) { match self { Self::Output => ("Output", "output"), Self::Errors => ("Errors", "errors") } }
    fn written(self) -> String { format!("Native::Lent::{}", self.names().1) }
    fn given(self) -> String {
        let (ty, name) = self.names();
        format!("std::world::output::{ty}::mk(o.thing(x86::Thread::Proceeds::About::{name}))")
    }
}

/// How `main` is called, and what comes back.
struct Shape { lent: Vec<Lent>, status: bool }

/// The file, and the proof about it.
pub(crate) struct Program { pub file: Vec<u8>, pub proof: String }

pub(crate) fn report() -> String {
    format!("{TARGET}\nProved: when Linux starts the program, that asks for what `main` in Heather asks for, and then for its\nend. docs/trust-base.md lists what is assumed about Linux.")
}

/// Whether only a program can pass something for this parameter.
pub(super) fn only_here(param: &str) -> bool { Lent::of(param).is_some() }

/// Whether a file has a `main`. One that can't be read may have it where the error is, and `make` says what is wrong there.
pub(crate) fn there(source: &str) -> bool {
    let ast = parse_file(source);
    !ast.errors.is_empty() || function(&ast, "main").is_some()
}

/// Compile `main` with all that it calls, and have the kernel check the proof about it.
pub(crate) fn make(workspace: &Workspace, roots: &files::Roots, main: &Export<'_>, keep_proof: bool) -> Result<Program, String> {
    let exports = std::slice::from_ref(main);
    let questions = Questions::new(roots, exports, keep_proof, &PROGRAM)?;
    questions.ask(workspace, |client| {
        let refuse = |why: &str| refusal(main, why);
        let mut code = Code::default();
        let (function, shape) = questions.main(client, main, &questions.modules[0], &mut code)?;
        let mut all = Vec::new();
        code.add_called(&mut all, &function.calls, 0, CALLS);
        let parts: Vec<_> = all.iter().map(|r| r.part.clone()).chain([function.part()]).collect();
        let names: Vec<_> = shape.lent.iter().map(|k| k.written()).collect();
        let definitions = format!("{RULES}\n{}    // The program: all its routines, and what `main` is lent.
    fn whole → Native::Standalone {{
        Native::Standalone {{
            target: Native::Target::usual,
            rules: rules,
            parts: [{}],
            name: main_native.routine.name,
            room: Native::Room::none,
            lent: [{}],
            status: {},
        }}
    }}\n\n", natives(&function, &code), parts.join(", "), names.join(", "), shape.status);
        let mut trial = client.elaborate(&questions.question(&format!("{definitions}    fn outcome → Nat {{ whole.outcome }}\n")))?;
        let last = trial.len() - 1;
        let file = match &text(&mut trial, last).map_err(|e| refuse(&e))?[..] {
            [1, file @ ..] if !file.is_empty() => file.to_vec(),
            [1, ..] => return Err(refuse("a file can't hold it: it is too large")),
            [0] => {
                // Some routine has no code. Looking at each by itself gives the reason.
                questions.compile_all(client, exports, &mut [function], &mut code)?;
                return Err(refuse("the compiler gave no answer"))
            }
            [0, why @ ..] => return Err(refuse(&String::from_utf8_lossy(why))),
            _ => return Err(refuse("the compiler gave no answer")),
        };
        let proof = proof(&questions.head, &definitions, &function, &shape, &code, &file);
        client.elaborate(&proof).map_err(|e| {
            let e = e.to_string();
            if e.contains("ran out of steps") { refuse(&too_long("this one")) }
            else { io::Error::other(format!("the kernel doesn't accept the proof about this program, which is a mistake in Heather:\n{e}")) }
        })?;
        Ok(Program { file, proof })
    })
}

impl Questions {
    /// Read `main`, and see what it is lent and what it returns.
    fn main<'a>(&self, client: &Client<'_>, export: &Export<'a>, module: &str, code: &mut Code) -> io::Result<(Compiled<'a>, Shape)> {
        let refuse = |why: &str| refusal(export, why);
        let path = format!("{module}::{}", export.name);
        let (signature, params) = self.source(export, module)?;
        // The parameters say all that a program has to know, so nothing else is asked first.
        let mut lent = Vec::new();
        for (_, text) in &params {
            let Some(k) = Lent::of(text) else {
                return Err(refuse(&format!("a program has nothing to pass for `{text}`. It can lend `out: &mut Output` and `errors: &mut Errors`")))
            };
            if lent.contains(&k) { return Err(refuse(&format!("it takes `&mut {}` twice, and a program has one", k.names().0))) }
            lent.push(k);
        }
        let result = signature.rsplit_once(')').and_then(|(_, rest)| rest.trim().strip_prefix(['→', '-'])).map(|ty| ty.trim_start_matches('>').trim());
        let status = match result {
            None | Some("" | "Unit" | "()") => false,
            Some("u8") => true,
            Some(ty) => return Err(refuse(&format!("it returns `{ty}`, and a program can only return its exit status, a `u8`"))),
        };
        let said = |e: io::Error| e.to_string().replace(&format!("{module}::"), "");
        let mut trial = client.elaborate(&self.question(&format!("    fn code → Native({path}) {{ by read }}\n"))).map_err(|e| refuse(&said(e)))?;
        let calls = code.callees(&mut trial, 0, NEEDS).ok_or_else(|| refuse("the reader's answer isn't code"))?;
        let number = trial.body(0).and_then(number);
        let main = Compiled { name: "main", path, signature, params: vec![], ways: vec![], number, calls, guard: None, separate: None, answer: Answer::default(), report: None };
        Ok((main, Shape { lent, status }))
    }
}

/// The module that says what the file is.
fn proof(head: &str, definitions: &str, main: &Compiled<'_>, shape: &Shape, code: &Code, file: &[u8]) -> String {
    let given: Vec<_> = shape.lent.iter().map(|k| k.given()).collect();
    // The status comes first, and lending gives each thing back.
    let count = given.len() + usize::from(shape.status);
    let back: String = (0..count).map(|i| {
        let at = match (i, i + 1 == count) { (_, true) => format!("after{}", ".snd".repeat(i)), _ => format!("after{}.fst", ".snd".repeat(i)) };
        format!("({at}{}, ", if i == 0 && shape.status { "" } else { ".thing" })
    }).collect();
    let back = format!("{back}(){}", ")".repeat(count));
    let call = if given.is_empty() { main.path.clone() } else { format!("{}({})", main.path, given.join(", ")) };
    let runs = format!("Native::runs(main_native, program, Native::link(main_native, program, Refl(), {}))", linked(&main.calls));
    let runs = if given.is_empty() { runs } else { format!("{runs}({})", given.iter().map(|g| format!("{g}, ((), ())")).collect::<Vec<_>>().join(", ")) };
    format!("// `heather build` wrote this together with a program. It says what that file is, and
// `heather check` proves it again.
{head}
namespace Proof {{
{definitions}    fn program → Native::Program() {{ Native::program_of(whole.parts) }}
{}
    // The status that `main` returns, and how the things of the program are then.
    fn main → whole.Main {{
        λ o => {{
            let after := {call};
            {back}
        }}
    }}

    theorem does: whole.Does(main) {{ Native::Standalone::Does::mk(⟨_, Refl()⟩, λ o _ _ => {runs}) }}

    fn file → List<u8> {{ {} }}

    // The compiler makes this file.
    theorem passes: whole.passes(file) = true {{ chain(Refl(), Refl()) }}

    // Whoever starts the file gets what `main` says.
    theorem made: whole.Made(main, file) {{ whole.made(main, does, file, passes) }}
}}
", links(code), literal(file))
}
