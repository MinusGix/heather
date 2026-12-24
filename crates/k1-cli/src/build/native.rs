//! `heather build` with the compiler that is written in Heather. The kernel
//! runs that compiler, and nothing here has to be right for the proof: this
//! writes a Heather module that says what the file is, and the kernel checks
//! it. The C header is the one output that no proof is about.
use super::*;
use heather_k1::{Decl, Fuel};
use heather_k1_modules::{Client, Elaborated};
use heather_syntax_v2::{Ast, DeclId, Item, parse_file};

/// What the compiler assumes about the processor.
const TARGET: &str = "Compiling for x86-64 (x86-64-v1), which every 64-bit x86 processor since 2003 can run.";
/// What one proof by evaluation may take. The elaborator has the same limit.
const STEPS: u64 = 100_000_000;
/// The module that questions are asked in, and that the proof is checked in. No
/// file of a project has a space in its name.
const QUESTIONS: &str = "the questions";

/// The modules that the proof is written with.
const LIBRARY: [&[&str]; 6] = [&["native", "native"], &["native", "forms"], &["native", "guard"], &["native", "object", "outcome"], &["native", "object", "exported"], &["native", "object", "guarded"]];

/// What tells which facts would have helped the optimizer.
const MISSING: &[&str] = &["native", "optimize", "missing"];

/// A value that fits in a register, or a buffer of them.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Type { Bit, Word(u32), Buffer(u32) }

/// A parameter in the source, and what a call passes for it. Proofs have nothing.
pub(crate) struct Param {
    name: String,
    pub text: String,
    pub passed: Vec<Type>,
    /// What the code makes sure of. For a proof: the code tests what it says. For
    /// other arguments: every value has the parameter's type.
    pub sure: bool,
}

/// A function with its code.
pub(crate) struct Compiled<'a> {
    name: &'a str,
    /// Its whole name, such as `main::sum`.
    path: String,
    /// The first line of its source.
    signature: String,
    pub params: Vec<Param>,
    /// The ways to return, each with the constructor's name if there are several.
    pub ways: Vec<(String, Vec<Type>)>,
    pub answer: Answer,
    /// The facts that would have helped the optimizer, if someone asked.
    facts: Option<String>,
}

/// What the compiler says about a function and those that it calls.
pub(crate) struct Answer {
    calls: Calls,
    /// If preconditions are tested before the function starts: which of them, and
    /// what the tests call.
    guard: Option<(Vec<bool>, Calls)>,
    /// The buffers that it changes.
    wrote: Vec<u8>,
    /// The words of stack that the functions that it calls and the tests need, if that is
    /// always the same.
    below: Option<u64>,
    /// The words of stack for itself.
    own: u64,
    pub code: Vec<u8>,
}

/// Native code that a function calls, with the numbers of those that it calls itself.
struct Callee { id: u32, name: String, calls: Vec<usize> }

/// The native code that a routine calls, and that those call. The first `direct`
/// ones it calls itself.
struct Calls { all: Vec<Callee>, direct: usize }

/// What the kernel is asked about: the files of some functions, and the
/// compiler in the library.
struct Questions {
    files: Vec<files::Source>,
    /// The module of each function.
    modules: Vec<String>,
    /// The imports that a question starts with.
    head: String,
    /// Whether to ask which facts would have helped the optimizer.
    missing: bool,
}

impl Questions {
    fn new(roots: &files::Roots, exports: &[Export<'_>], keep_proof: bool, missing: bool) -> Result<Self, String> {
        let library = || LIBRARY.iter().chain(missing.then_some(&MISSING));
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
        let mut own_names = Vec::new();
        for entry in &entries[..own] {
            let path = entry.canonicalize().map_err(|e| format!("{}: {e}", entry.display()))?;
            let at = files.iter().position(|f| f.path == path).ok_or("expected entry file")?;
            if !files[at].name.split("::").all(valid) {
                let name = format!("file{at}");
                if files.iter().any(|f| f.name == name) { return Err(format!("{}: rename this file, so that a module can import it", entry.display())) }
                if keep_proof { return Err(format!("{}: --proof needs a file inside the import root, so that the proof can import it", entry.display())) }
                files[at].name = name;
            }
            own_names.push((path, files[at].name.clone()));
        }
        let module = |entry: &Path| -> Result<String, String> {
            let path = entry.canonicalize().map_err(|e| format!("{}: {e}", entry.display()))?;
            Ok(own_names.iter().find(|f| f.0 == path).ok_or("expected entry file")?.1.clone())
        };
        let modules = exports.iter().map(|e| module(&e.entry)).collect::<Result<Vec<_>, _>>()?;
        let mut imports: Vec<_> = library().map(|m| m.join("::")).collect();
        for (_, name) in own_names { if !imports.contains(&name) { imports.push(name) } }
        // A file with `register native` can have code that these functions call, and
        // the optimizer uses each `rule theorem`.
        for f in &files { if ["register native", "rule theorem"].iter().any(|s| f.text.contains(s)) && f.name.split("::").all(valid) && !imports.contains(&f.name) { imports.push(f.name.clone()) } }
        let head = format!("import native::native::{{ Native }};\nimport native::guard::{{ Guard }};\n{}", imports.iter().map(|m| format!("import {m};\n")).collect::<String>());
        imports.splice(0..0, ["native::native".into(), "native::guard".into()]);
        files.push(files::Source { path: QUESTIONS.into(), text: head.clone(), name: QUESTIONS.into(), imports, library: false });
        Ok(Self { files, modules, head, missing })
    }

    /// Ask with the compiler and the functions at hand.
    fn ask<T>(&self, workspace: &Workspace, answer: impl FnOnce(&Client<'_>) -> io::Result<T>) -> Result<T, String> {
        // Most of these files are the proof that the compiler is right.
        if heather_k1_modules::unchecked(workspace.caches(), &self.files) > 100 {
            eprintln!("Checking the compiler, which is a part of the library, before its first use. This takes a minute or more, once.");
        }
        let built = workspace.build(&self.files)?;
        // The proof would be worth as much as the axiom.
        for file in &self.files {
            if let Some(name) = built.declared.get(&file.name).and_then(|d| d.axioms.first()) {
                return Err(format!("{} has the axiom `{name}`, and code whose proof may rest on one is never made.\nProve it, or move the function to a file that doesn't import this one", files::label(&file.path)))
            }
        }
        built.with_client(QUESTIONS, answer).map_err(|e| e.to_string())
    }

    /// Let the kernel work out what the bytes of a function are.
    fn compile<'a>(&self, client: &Client<'_>, export: &Export<'a>, module: &str) -> io::Result<Compiled<'a>> {
        let refuse = |why: &str| io::Error::other((export.refuse)(&format!("cannot compile {}: {why}", export.name)));
        let path = format!("{module}::{}", export.name);
        let source = |outcome: &str| format!("{}namespace Trial {{\n    fn code → Native({path}) {{ by read }}\n    fn guard → Guard(code) {{ by read }}\n    fn rules → Native::Optimize::Rules() {{ by rules }}\n{outcome}}}\n", self.head);
        let file = self.files.iter().find(|f| f.name == *module).unwrap();
        let ast = parse_file(&file.text);
        let Some(id) = function(&ast, export.name) else {
            let near = files::nearest(export.name, ast.symbols.iter().copied().filter(|name| function(&ast, name).is_some()));
            let hint = near.map_or(String::new(), |near| format!("\nDid you mean `{}{near}`?", export.prefix));
            return Err(refuse(&format!("{} has no `fn` of this name, and only a function has code{hint}", files::label(&file.path))))
        };
        let (signature, params) = source_of(&file.text, &ast, id);
        let mentions_nat = params.iter().map(|p| p.1.as_str()).chain(signature.rsplit(')').next()).any(|text| text.split(|c: char| !c.is_alphanumeric()).any(|word| word == "Nat"));
        let advice = if mentions_nat { "\nA `Nat` can be larger than any register. Use a word, such as `u64`" } else { "" };
        // The module can have a name that nobody wrote.
        let said = |e: io::Error| e.to_string().replace(&format!("{module}::"), "");
        let mut trial = client.elaborate(&source("")).map_err(|e| refuse(&(said(e) + advice)))?;
        // issues/native-reader-long-functions.md
        if trial.body(0).is_some_and(|body| wire::encode(&[Decl::Def { univ_params: 0, ty: Node::Nat.expr(), body: body.clone(), reducible: true }]).is_err()) {
            return Err(refuse("it is too long: what the reader makes of it is nested more deeply than a proof may be.\nSplit the function into shorter ones"))
        }
        let odd = || refuse("the reader's answer isn't code");
        let calls = callees(&mut trial, 0, NEEDS).ok_or_else(odd)?;
        let (tested, open) = trial.body(1).and_then(|guard| Some((bits(&trial, guard, TESTED)?, bits(&trial, guard, OPEN)?))).ok_or_else(odd)?;
        let guard = if tested.contains(&true) { Some((tested.clone(), callees(&mut trial, 1, GUARD_NEEDS).ok_or_else(odd)?)) } else { None };
        let asking = guard.as_ref().map_or("[]".into(), |g| parts("Native::guard_part(guard)", &g.1));
        let outcome = format!("    fn outcome → Nat {{ Native::outcome(rules, {}, code.routine, {asking}) }}\n", parts("Native::part(code)", &calls));
        let mut trial = client.elaborate(&source(&outcome)).map_err(|e| refuse(&said(e)))?;
        let bytes = text(&mut trial, 3).map_err(|e| refuse(&e))?;
        let answer = match &bytes[..] {
            [0, why @ ..] => return Err(refuse(&String::from_utf8_lossy(why))),
            [1, rest @ ..] => answer(rest, calls, guard),
            _ => None,
        }.ok_or_else(|| refuse("the compiler gave no answer"))?;
        let shape = trial.body(0).and_then(|body| shape(&trial, body)).filter(|shape| shape.passed.len() == params.len())
            .ok_or_else(|| refuse("it isn't clear what a call passes"))?;
        // What isn't passed is a precondition, and that speaks of what is.
        if let Some((_, text)) = params.iter().zip(&shape.passed).find_map(|(p, how)| matches!(how, Passed::Nothing { closed: true }).then_some(p)) {
            return Err(refuse(&format!("a call can't pass `{text}`, and it says nothing about the other arguments{advice}")))
        }
        let (mut tested, mut open) = (tested.into_iter(), open.into_iter());
        let params = params.into_iter().zip(shape.passed).map(|((name, text), passed)| {
            let (passed, sure) = match passed { Passed::These(types) => (types, open.next()), Passed::Nothing { .. } => (vec![], tested.next()) };
            Param { name, text, passed, sure: sure == Some(true) }
        }).collect();
        let mut compiled = Compiled { name: short(export.name), path: path.clone(), signature, params, ways: shape.ways, answer, facts: None };
        if self.missing {
            let report = format!("    fn missing → Nat {{ 1 * native::object::outcome::Native::as_number(Native::Optimize::Missing::report(rules, {}, Native::part(code)))(1) }}\n", compiled.value_names());
            let found = client.elaborate(&source(&report)).map_err(|e| e.to_string()).and_then(|mut trial| text(&mut trial, 3));
            compiled.facts = Some(match found {
                Ok(lines) if lines.is_empty() => format!("{}: no fact is missing that a rule asks for.", compiled.name),
                Ok(lines) => format!("{}:\n{}", compiled.name, String::from_utf8_lossy(&lines).lines().map(|l| format!("  {l}\n")).collect::<String>().trim_end()),
                Err(why) => format!("{}: can't say which facts are missing: {why}", compiled.name),
            });
        }
        Ok(compiled)
    }
}

/// The name without its namespaces.
pub(super) fn short(name: &str) -> &str { name.rsplit("::").next().unwrap() }

/// Compile the functions, put them in an object file, and have the kernel
/// check the proof about it.
pub(crate) fn make<'a>(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'a>], keep_proof: bool, missing: bool) -> Result<Made<'a>, String> {
    let questions = Questions::new(roots, exports, keep_proof, missing)?;
    questions.ask(workspace, |client| {
        // First let the kernel work out what the bytes are.
        let functions = exports.iter().zip(&questions.modules).map(|(export, module)| questions.compile(client, export, module)).collect::<io::Result<Vec<_>>>()?;
        let source = format!("{}namespace Trial {{\n    fn outcome → Nat {{ Elf::file_outcome({}) }}\n}}\n", questions.head, list(&functions));
        let object = text(&mut client.elaborate(&source)?, 0).map_err(io::Error::other)?;
        if object.is_empty() { return Err(io::Error::other("an object file can't hold these functions: their names or sizes don't fit")) }

        // Then have it check that they are, and what follows from that.
        let proof = proof(&questions.head, &functions, &object);
        client.elaborate(&proof).map_err(|e| {
            let e = e.to_string();
            let longest = functions.iter().zip(exports).max_by_key(|(f, _)| f.answer.code.len());
            io::Error::other(match longest {
                Some((f, export)) if e.contains("ran out of steps") => (export.refuse)(&format!("cannot compile {}: {}", export.name, too_long(&format!("this one with {} bytes of code", f.answer.code.len())))),
                _ => format!("the kernel doesn't accept the proof about this code, which is a mistake in Heather:\n{e}"),
            })
        })?;
        Ok(Made { functions, object, proof })
    })
}

/// Functions in an object file, which the kernel has checked.
pub(crate) struct Made<'a> { pub functions: Vec<Compiled<'a>>, object: Vec<u8>, proof: String }

/// The object file, the header and the proof.
pub(super) fn build(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'_>], keep_proof: bool, missing: bool) -> Result<Output, String> {
    let made = make(workspace, roots, exports, keep_proof, missing)?;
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
    Ok(Output { header: header(&each.concat()), tested, assumed, facts: made.functions.iter().filter_map(|f| f.facts.clone()).collect(), object: made.object, proof: made.proof })
}

/// `facts` says for each function which facts would have helped the optimizer.
pub(super) struct Output { pub object: Vec<u8>, pub header: String, pub proof: String, pub facts: Vec<String>, tested: String, assumed: String }

/// What was made, and what someone who uses it can rely on.
pub(super) fn report(made: &Output, count: usize) -> String {
    let these = if count == 1 { "the function in the object file does what the one in Heather says" } else { "the functions in the object file do what the ones in Heather say" };
    let tested = if made.tested.is_empty() { String::new() } else { format!("\nTested at each call, which stops the program if it doesn't hold:{}", made.tested) };
    let assumed = if made.assumed.is_empty() { String::new() } else { format!("\nAssumed about the caller:{}", made.assumed) };
    format!("{TARGET}\nProved: {these}, for all arguments. The header isn't proved, and\ndocs/trust-base.md lists what is assumed about the linker and the system.{tested}{assumed}")
}

/// Take apart what `Native::outcome` says after the first byte.
fn answer(bytes: &[u8], calls: Calls, guard: Option<(Vec<bool>, Calls)>) -> Option<Answer> {
    let (&n, rest) = bytes.split_first()?;
    let (wrote, rest) = rest.split_at_checked(n as usize)?;
    let (&fixed, rest) = rest.split_first()?;
    let (below, rest) = rest.split_first_chunk()?;
    let (own, code) = rest.split_first_chunk()?;
    Some(Answer { calls, guard, wrote: wrote.to_vec(), below: (fixed == 1).then(|| u64::from_le_bytes(*below)), own: u64::from_le_bytes(*own), code: code.to_vec() })
}

/// The routines of a program that starts with `first`.
fn parts(first: &str, calls: &Calls) -> String {
    let parts = std::iter::once(first.to_owned()).chain(calls.all.iter().map(|c| format!("Native::part({})", c.name)));
    format!("[{}]", parts.collect::<Vec<_>>().join(", "))
}

// Where the terms made by `by read` have these fields. The types come first.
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

/// The native code that a term made by `by read` needs, by the number and the
/// name of each constant. `needs` is a function of the program, and gives
/// pairs that say of each one that the program has it.
fn needs(trial: &Elaborated<'_>, code: &Expr, field: usize) -> Option<Vec<(u32, String)>> {
    let (_, args) = code.spine();
    let Node::Lam(_, all) = &**args.get(field)? else { return None };
    let (mut rest, mut out) = (all.clone(), Vec::new());
    loop {
        let (_, args) = rest.spine();
        let [one, more] = &args[..] else { return Some(out) };
        let (_, linked) = one.spine();
        let Node::Const(id, _) = &**linked.get(2)? else { return None };
        let symbol = trial.import(*id)?;
        out.push((*id, format!("{}::{}", symbol.module, symbol.name)));
        rest = more.clone();
    }
}

/// All native code that declaration `i` calls.
fn callees(trial: &mut Elaborated<'_>, i: usize, field: usize) -> Option<Calls> {
    let mut all: Vec<Callee> = needs(trial, trial.body(i)?, field)?.into_iter().map(|(id, name)| Callee { id, name, calls: vec![] }).collect();
    let (mut i, direct) = (0, all.len());
    while i < all.len() {
        let code = trial.imported_value(all[i].id, &mut Fuel::new(STEPS)).ok()?;
        for (id, name) in needs(trial, &code, NEEDS)? {
            let at = all.iter().position(|c| c.id == id).unwrap_or_else(|| { all.push(Callee { id, name, calls: vec![] }); all.len() - 1 });
            all[i].calls.push(at);
        }
        i += 1;
    }
    Some(Calls { all, direct })
}

fn too_long(what: &str) -> String {
    format!("the kernel has to run the compiler for the proof, and {what} takes more than the {} million steps that one proof may take.\nSplit the function into shorter ones", STEPS / 1_000_000)
}

/// The bytes that a number stands for. It starts with a 1 for those that begin with zeros.
fn text(trial: &mut Elaborated<'_>, i: usize) -> Result<Vec<u8>, String> {
    let value = trial.value(i, &mut Fuel::new(STEPS)).map_err(|e| match e {
        heather_k1::Error::Fuel => too_long("this one"),
        e => format!("the kernel can't run the compiler on it ({e:?})"),
    })?;
    let words = match &*value {
        &Node::NatLit(n) => vec![n],
        Node::NatBig(words) => words.clone(),
        Node::Zero => vec![],
        _ => return Err("the compiler gave no answer".into()),
    };
    let mut bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    while bytes.last() == Some(&0) { bytes.pop(); }
    bytes.pop();
    bytes.reverse();
    Ok(bytes)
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

/// The declaration of a function. Its name includes its namespaces.
fn function(ast: &Ast<'_>, name: &str) -> Option<DeclId> {
    fn find(ast: &Ast<'_>, ids: &[DeclId], scope: &str, name: &str) -> Option<DeclId> {
        ids.iter().find_map(|&id| match &ast[id].kind.item {
            Item::Namespace(n, inner) => find(ast, inner, &format!("{scope}{}::", ast[n.kind]), name),
            Item::Mutual(inner) => find(ast, inner, scope, name),
            Item::Fn(h, ..) => {
                let qualifier: String = heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect();
                (format!("{scope}{qualifier}{}", ast[h.name.kind]) == name).then_some(id)
            }
            _ => None,
        })
    }
    find(ast, &ast.roots, "", name)
}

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
    let lines: Vec<String> = bytes.chunks(32).map(|line| format!("b\"{}\"", line.iter().map(|b| format!("\\x{b:02x}")).collect::<String>())).collect();
    format!("Elf::lines([\n        {}\n    ])", lines.join(",\n        "))
}

fn list(functions: &[Compiled<'_>]) -> String {
    let each: Vec<_> = functions.iter().map(|f| format!("Elf::Function::mk(b\"{}\", {})", f.name, literal(&f.answer.code))).collect();
    format!("[{}]", each.join(", "))
}

/// Theorems that the program `{of}_…` has the code in `calls`, each after those that it
/// calls, and the proof that it has all that the first routine calls.
fn links(of: &str, program: &str, calls: &Calls, out: &mut String) -> String {
    let has = |these: &mut dyn Iterator<Item = usize>| {
        let these: Vec<_> = these.map(|k| format!("({of}_calls_{k}, ")).collect();
        format!("{}(){}", these.concat(), ")".repeat(these.len()))
    };
    // A function calls only what has code already.
    let mut done = vec![false; calls.all.len()];
    while let Some(k) = (0..done.len()).find(|&k| !done[k] && calls.all[k].calls.iter().all(|&c| done[c])) {
        let Callee { name, calls, .. } = &calls.all[k];
        *out += &format!("    theorem {of}_calls_{k}: Native::LinkedCode(_, _, {name}, {program}) {{ Native::link({name}, {program}, Refl(), {}) }}\n\n", has(&mut calls.iter().copied()));
        done[k] = true;
    }
    has(&mut (0..calls.direct))
}

fn proof(head: &str, functions: &[Compiled<'_>], object: &[u8]) -> String {
    let mut out = format!("// `heather build` wrote this together with an object file. It says what that file is, and\n// `heather check` proves it again.\n{head}\nnamespace Proof {{\n    // What the optimizer may use: every `rule theorem` in scope.\n    fn rules → Native::Optimize::Rules() {{ by rules }}\n\n");
    let stack = |f: &Compiled<'_>| f.answer.below.map_or("None".into(), |n| format!("Some({n})"));
    for f in functions {
        let name = f.name;
        out += &format!("    // `{}` in the compiler's language, and its machine code.\n    fn {name}_native → Native({0}) {{ by read }}\n\n", f.path);
        let mut made = format!("Native::plain_code(rules, {name}_parts, {name}_native.routine)");
        if let Some((_, calls)) = &f.answer.guard {
            out += &format!("    // The tests of its preconditions.\n    fn {name}_guard → Guard({name}_native) {{ by read }}\n\n    fn {name}_asking → List<Native::Part> {{ {} }}\n\n", parts(&format!("Native::guard_part({name}_guard)"), calls));
            made = format!("Native::tested_code(rules, {name}_parts, {name}_native.routine, {name}_asking, Native::guard_of({name}_guard.name, {name}_native.routine))");
        }
        out += &format!("    // It, and the functions that it calls.\n    fn {name}_parts → List<Native::Part> {{ {} }}\n\n    // The words of stack that those need, and the bytes.\n    theorem {name}_code: {made} = Some(Native::CodeFor::mk({}, {})) {{ chain(Refl(), Refl()) }}\n\n", parts(&format!("Native::part({name}_native)"), &f.answer.calls), stack(f), literal(&f.answer.code));
    }
    out += &format!("    fn functions → List<Elf::Function> {{ {} }}\n\n    // The object file.\n    fn file → List<u8> {{ {} }}\n\n    theorem written: Elf::object(functions) = Some(file) {{ Elf::is_file_sound(Elf::object(functions), file, chain(Refl(), Refl())) }}\n", list(functions), literal(object));
    for (i, f) in functions.iter().enumerate() {
        out.push('\n');
        let name = f.name;
        let place = format!("{}Inl(Refl()){}", "Inr(".repeat(i), ")".repeat(i));
        let program = format!("Native::program_of({name}_parts)");
        let has = links(name, &program, &f.answer.calls, &mut out);
        let link = format!("Native::link({name}_native, {program}, Refl(), {has})");
        let guard = f.answer.guard.as_ref().map(|(tested, calls)| {
            let has = links(&format!("{name}_guard"), &format!("Native::program_of({name}_asking)"), calls, &mut out);
            (tested.iter().map(bool::to_string).collect::<Vec<_>>().join(", "), has)
        });
        out += &format!("    // Whoever links and loads the file and calls `{name}` gets what `{}` returns.\n", f.path);
        out += &match guard {
            None => format!("    theorem {name}_exported: Elf::Exported(file, b\"{name}\", rules, {name}_parts, {name}_native, Nil, {}) {{ Elf::exported(written, {place}, rules, {name}_parts, {name}_native, {name}_code, {link}) }}\n", stack(f)),
            Some((tested, has)) => format!("    // If a precondition that is tested doesn't hold, the call stops the program. The list says which are.\n    theorem {name}_exported: Elf::Exported(file, b\"{name}\", rules, {name}_parts, {name}_native, [{tested}], {}) {{ Elf::exported_tested(written, {place}, rules, {name}_parts, {name}_native, {name}_asking, {name}_guard, {name}_code, {link}, Refl(), {has}) }}\n", stack(f)),
        };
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
    fn words(self) -> usize { if matches!(self, Self::Buffer(_)) { 2 } else { 1 } }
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
        format!("[{}]", all.map(|name| format!("b\"{}\"", name.bytes().map(|b| format!("\\x{b:02x}")).collect::<String>())).collect::<Vec<_>>().join(", "))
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
                        let writes = self.answer.wrote.contains(&(buffers.len() as u8));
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
        let mut tested: Vec<_> = self.params.iter().filter(|p| p.passed.is_empty() && p.sure).map(|p| p.text.clone()).collect();
        for p in self.params.iter().filter(|p| !p.sure) {
            assumed.push(if p.passed.is_empty() { p.text.clone() } else { format!("{}, with a proof in it that isn't passed", p.text) })
        }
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
        let notes: String = notes.iter().map(|n| format!(" * {}\n", n.replace("*/", "* /").replace("/*", "/ *"))).collect();
        let args = if args.is_empty() { "void".into() } else { args.join(", ") };
        let names = if self.ways.len() > 1 { format!("enum {{ {} }};\n", self.constructors().collect::<Vec<_>>().join(", ")) } else { String::new() };
        (format!("\n/*\n{notes} */\n{names}{own}{result} {}({args});\n", self.name), [tested, assumed])
    }
}

fn header(each: &str) -> String {
    format!("/* Written by `heather build`. The calls follow the C convention of Linux on x86-64. */\n#pragma once\n#include <stdbool.h>\n#include <stdint.h>\n\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n{each}\n#ifdef __cplusplus\n}}\n#endif\n")
}
