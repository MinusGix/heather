//! `heather build` with the compiler that is written in Heather. The kernel
//! runs that compiler, and nothing here has to be right for the proof: this
//! writes a Heather module that says what the file is, and the kernel checks
//! it. The C header is the one output that no proof is about.
use super::*;
use heather_k1::{Decl, Fuel};
use heather_k1_modules::{Build, Elaborated};
use heather_syntax_v2::{Ast, DeclId, Item, Surface, parse_file};

/// What the compiler assumes about the processor.
const TARGET: &str = "Compiling for x86-64 (x86-64-v1), which every 64-bit x86 processor since 2003 can run.";
/// What one proof by evaluation may take. The elaborator has the same limit.
const STEPS: u64 = 100_000_000;
/// The module that questions are asked in, and the one with the proof. No file
/// of a project has a space in its name.
const QUESTIONS: &str = "the questions";
const PROOF: &str = "the proof";

/// The modules that the proof is written with.
/// What tells which facts would have helped the optimizer.
const MISSING: &[&str] = &["native", "optimize", "missing"];

const LIBRARY: [&[&str]; 4] = [&["native", "native"], &["native", "forms"], &["native", "object", "exported"], &["native", "object", "outcome"]];

/// A value that fits in a register, or a buffer of them.
#[derive(Clone, Copy, PartialEq)]
enum Type { Bit, Word(u32), Buffer(u32) }

/// A parameter in the source, and what a call passes for it. Proofs have nothing.
struct Param { name: String, text: String, passed: Vec<Type> }

/// A function with its code.
struct Compiled<'a> {
    name: &'a str,
    /// Its whole name, such as `main::sum`.
    path: String,
    /// The first line of its source.
    signature: String,
    params: Vec<Param>,
    /// The ways to return, each with the constructor's name if there are several.
    ways: Vec<(String, Vec<Type>)>,
    answer: Answer,
}

/// What the compiler says about a function and those that it calls.
struct Answer {
    /// The native code of the functions that it calls, and of those that they call.
    calls: Vec<Callee>,
    /// How many of them, from the first on, it calls itself.
    direct: usize,
    /// The buffers that it changes.
    wrote: Vec<u8>,
    /// The words of stack that the functions that it calls need, if that is always the same.
    below: Option<u64>,
    /// The words of stack for itself.
    own: u64,
    code: Vec<u8>,
}

/// Native code that a function calls, with the numbers of those that it calls itself.
struct Callee { id: u32, name: String, calls: Vec<usize> }

/// Compile the functions and check the proof about the file. Returns the
/// object file, the header and the proof.
pub(super) fn build(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'_>], names: &[&str], keep_proof: bool, missing: bool) -> Result<Output, String> {
    let library = LIBRARY.iter().chain(missing.then_some(&MISSING))
        .map(|module| roots.locate(module).ok_or_else(|| format!("there is no module `{}`{}", module.join("::"), roots.no_module(module))))
        .collect::<Result<Vec<_>, _>>()?;
    let mut entries: Vec<&Path> = exports.iter().map(|e| e.entry.as_path()).collect();
    entries.sort();
    entries.dedup();
    let own = entries.len();
    entries.extend(library.iter().map(PathBuf::as_path));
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
    let mut imports = LIBRARY.map(|m| m.join("::")).to_vec();
    if missing { imports.push(MISSING.join("::")) }
    for (_, name) in &own_names { if !imports.contains(name) { imports.push(name.clone()) } }
    // A file with `register native` can have code that these functions call, and
    // the optimizer uses each `rule theorem`.
    for f in &files { if ["register native", "rule theorem"].iter().any(|s| f.text.contains(s)) && f.name.split("::").all(valid) && !imports.contains(&f.name) { imports.push(f.name.clone()) } }
    let modules = exports.iter().map(|e| module(&e.entry)).collect::<Result<Vec<_>, _>>()?;
    let head = format!("import native::native::{{ Native }};\n{}", imports.iter().map(|m| format!("import {m};\n")).collect::<String>());
    imports.insert(0, "native::native".into());

    // First let the kernel work out what the bytes are.
    files.push(files::Source { path: QUESTIONS.into(), text: head.clone(), name: QUESTIONS.into(), imports });
    let built = workspace.build(&files)?;
    let mut facts = Vec::new();
    let (functions, object) = built.with_client(QUESTIONS, |client| {
        let mut functions = Vec::new();
        for ((export, module), &name) in exports.iter().zip(&modules).zip(names) {
            let refuse = |why: &str| io::Error::other((export.refuse)(&format!("cannot compile {}: {why}", export.name)));
            let path = format!("{module}::{}", export.name);
            let source = |calls: &[Callee]| format!("{head}namespace Trial {{\n    fn rules → Native::Optimize::Rules() {{ by rules }}\n    fn code → Native({path}) {{ by read }}\n    fn outcome → Nat {{ Native::outcome(rules, {}, code.routine) }}\n}}\n", parts("code", calls));
            let mut trial = client.elaborate(&source(&[])).map_err(|e| refuse(&e.to_string()))?;
            // issues/native-reader-long-functions.md
            if trial.body(1).is_some_and(|body| wire::encode(&[Decl::Def { univ_params: 0, ty: Node::Nat.expr(), body: body.clone(), reducible: true }]).is_err()) {
                return Err(refuse("it is too long: what the reader makes of it is nested more deeply than a proof may be.\nSplit the function into shorter ones"))
            }
            let (calls, direct) = callees(&mut trial).ok_or_else(|| refuse("the reader's answer isn't code"))?;
            if !calls.is_empty() { trial = client.elaborate(&source(&calls)).map_err(|e| refuse(&e.to_string()))? }
            let bytes = text(&mut trial, 2).map_err(|e| refuse(&e))?;
            let answer = match &bytes[..] {
                [0, why @ ..] => return Err(refuse(&String::from_utf8_lossy(why))),
                [1, rest @ ..] => answer(rest, calls, direct),
                _ => None,
            }.ok_or_else(|| refuse("the compiler gave no answer"))?;
            let file = files.iter().find(|f| f.name == *module).unwrap();
            let (signature, params) = source_of(&file.text, export.name).ok_or_else(|| refuse("its source has no signature"))?;
            let shape = trial.body(1).and_then(|body| shape(&trial, body)).ok_or_else(|| refuse("it has no C type"))?;
            if shape.passed.len() != params.len() { return Err(refuse("it has no C type")) }
            let params = params.into_iter().zip(shape.passed).map(|((name, text), passed)| Param { name, text, passed }).collect();
            let compiled = Compiled { name, path: path.clone(), signature, params, ways: shape.ways, answer };
            compiled.result().map_err(refuse_text(&refuse))?;
            if missing {
                let source = format!("{}namespace Trial {{\n    fn missing → Nat {{ 1 * native::object::outcome::Native::as_number(Native::Optimize::Missing::report(rules, {}, Native::part(code)))(1) }}\n}}\n", source(&[]), compiled.value_names());
                let found = client.elaborate(&source).map_err(|e| e.to_string()).and_then(|mut trial| text(&mut trial, 3));
                facts.push(match found {
                    Ok(lines) if lines.is_empty() => format!("{name}: no fact is missing that a rule asks for."),
                    Ok(lines) => format!("{name}:\n{}", String::from_utf8_lossy(&lines).lines().map(|l| format!("  {l}\n")).collect::<String>().trim_end()),
                    Err(why) => format!("{name}: can't say which facts are missing: {why}"),
                })
            }
            functions.push(compiled);
        }
        let source = format!("{head}namespace Trial {{\n    fn outcome → Nat {{ Elf::file_outcome({}) }}\n}}\n", list(&functions));
        let object = text(&mut client.elaborate(&source)?, 0).map_err(io::Error::other)?;
        if object.is_empty() { return Err(io::Error::other("an object file can't hold these functions: their names or sizes don't fit")) }
        Ok((functions, object))
    }).map_err(|e| e.to_string())?;

    // Then have it check that they are, and what follows from that.
    let proof = proof(&head, &functions, &object);
    let last = files.last_mut().unwrap();
    (last.path, last.name, last.text) = (PROOF.into(), PROOF.into(), proof.clone());
    let checked: Build = workspace.build(&files).map_err(|e| {
        match functions.iter().zip(exports).find(|(f, _)| e.contains(&format!("theorem {}_code", f.name))) {
            Some((f, export)) if e.contains("ran out of steps") => (export.refuse)(&format!("cannot compile {}: {}", export.name, too_long(&format!("this one with {} bytes of code", f.answer.code.len())))),
            _ => format!("the kernel doesn't accept the proof about this file, which is a mistake in Heather:\n{e}"),
        }
    })?;
    drop(checked);
    Ok(Output { object, header: header(&functions), proof, facts })
}

/// `facts` says for each function which facts would have helped the optimizer.
pub(super) struct Output { pub object: Vec<u8>, pub header: String, pub proof: String, pub facts: Vec<String> }

/// What was made, and what someone who uses it can rely on.
pub(super) fn report(names: &[&str]) -> String {
    let these = if names.len() == 1 { "the function in the object file does what the one in Heather says" } else { "the functions in the object file do what the ones in Heather say" };
    format!("{TARGET}\nProved: {these}, for all arguments. The header isn't proved, and\ndocs/trust-base.md lists what is assumed about the linker and the caller.")
}

fn refuse_text<'a>(refuse: &'a dyn Fn(&str) -> io::Error) -> impl Fn(String) -> io::Error + 'a { move |why| refuse(&why) }

/// Take apart what `Native::outcome` says after the first byte.
fn answer(bytes: &[u8], calls: Vec<Callee>, direct: usize) -> Option<Answer> {
    let (&n, rest) = bytes.split_first()?;
    let (wrote, rest) = rest.split_at_checked(n as usize)?;
    let (&fixed, rest) = rest.split_first()?;
    let (below, rest) = rest.split_first_chunk()?;
    let (own, code) = rest.split_first_chunk()?;
    Some(Answer { calls, direct, wrote: wrote.to_vec(), below: (fixed == 1).then(|| u64::from_le_bytes(*below)), own: u64::from_le_bytes(*own), code: code.to_vec() })
}

/// The routines of a program that starts with `first`.
fn parts(first: &str, calls: &[Callee]) -> String {
    let names = std::iter::once(first).chain(calls.iter().map(|c| &*c.name));
    format!("[{}]", names.map(|name| format!("Native::part({name})")).collect::<Vec<_>>().join(", "))
}

/// The native code that a term made by `by read` needs, by the number and the
/// name of each constant. `needs` is a function of the program, and gives
/// pairs that say of each one that the program has it.
fn needs(trial: &Elaborated<'_>, code: &Expr) -> Option<Vec<(u32, String)>> {
    let (_, args) = code.spine();
    let Node::Lam(_, all) = &**args.get(5)? else { return None };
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

/// All native code that the first declaration calls, and how many of these it calls
/// itself. Those come first.
fn callees(trial: &mut Elaborated<'_>) -> Option<(Vec<Callee>, usize)> {
    let mut out: Vec<Callee> = needs(trial, trial.body(1)?)?.into_iter().map(|(id, name)| Callee { id, name, calls: vec![] }).collect();
    let (mut i, direct) = (0, out.len());
    while i < out.len() {
        let code = trial.imported_value(out[i].id, &mut Fuel::new(STEPS)).ok()?;
        for (id, name) in needs(trial, &code)? {
            let at = out.iter().position(|c| c.id == id).unwrap_or_else(|| { out.push(Callee { id, name, calls: vec![] }); out.len() - 1 });
            out[i].calls.push(at);
        }
        i += 1;
    }
    Some((out, direct))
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

struct Shape { passed: Vec<Vec<Type>>, ways: Vec<(String, Vec<Type>)> }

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
            "takes" => { passed.push(types(&args[1])?); &args[6] }
            "knows" => { passed.push(vec![]); &args[4] }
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

/// Whether a function is a `spec fn`. One that is called by another function
/// isn't found: issues/spec-fn-in-compiled-code.md.
pub(super) fn is_spec(source: &str, name: &str) -> bool {
    let ast = parse_file(source);
    function(&ast, name).is_some_and(|id| ast.syntax.iter().any(|s| matches!(s, Surface::Modifier(of, word) if *of == id && ast[word.kind] == "spec")))
}

/// The signature of a function as its source has it, and its parameters: each
/// name, and what was written for it.
fn source_of(source: &str, name: &str) -> Option<(String, Vec<(String, String)>)> {
    let ast = parse_file(source);
    let id = function(&ast, name)?;
    let Item::Fn(h, _, body) = &ast[id].kind.item else { return None };
    let signature = source.get(ast[id].span.start as usize..ast[*body].span.start as usize)?;
    let params = h.params.iter().map(|p| {
        let name = ast[p.kind.name.kind].to_owned();
        let ty = source.get(ast[p.kind.ty].span.start as usize..ast[p.kind.ty].span.end as usize).unwrap_or("");
        let text = format!("{name}: {}", ty.split_whitespace().collect::<Vec<_>>().join(" "));
        (name, text)
    }).collect();
    Some((signature.trim_end().trim_end_matches('{').split_whitespace().collect::<Vec<_>>().join(" "), params))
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

fn proof(head: &str, functions: &[Compiled<'_>], object: &[u8]) -> String {
    let mut out = format!("// `heather build` wrote this together with an object file. It says what that file is, and\n// `heather check` proves it again.\n{head}\nnamespace Proof {{\n    // What the optimizer may use: every `rule theorem` in scope.\n    fn rules → Native::Optimize::Rules() {{ by rules }}\n\n");
    for f in functions {
        let stack = f.answer.below.map_or("None".into(), |n| format!("Some({n})"));
        out += &format!("    // `{0}` in the compiler's language, and its machine code.\n    fn {1}_native → Native({0}) {{ by read }}\n\n    // It, and the functions that it calls.\n    fn {1}_parts → List<Native::Part> {{ {2} }}\n\n    // The words of stack that those need, and the bytes.\n    theorem {1}_code: Native::code_for(rules, {1}_parts, {1}_native.routine) = Some(Native::CodeFor::mk({stack}, {3})) {{ chain(Refl(), Refl()) }}\n\n", f.path, f.name, parts(&format!("{}_native", f.name), &f.answer.calls), literal(&f.answer.code));
    }
    out += &format!("    fn functions → List<Elf::Function> {{ {} }}\n\n    // The object file.\n    fn file → List<u8> {{ {} }}\n\n    theorem written: Elf::object(functions) = Some(file) {{ Elf::is_file_sound(Elf::object(functions), file, chain(Refl(), Refl())) }}\n", list(functions), literal(object));
    for (i, f) in functions.iter().enumerate() {
        let place = format!("{}Inl(Refl()){}", "Inr(".repeat(i), ")".repeat(i));
        let calls = &f.answer.calls;
        let program = format!("Native::program_of({}_parts)", f.name);
        // Each one after those that it calls. A function calls only what has code already.
        let mut done = vec![false; calls.len()];
        let links = |of: &mut dyn Iterator<Item = usize>| of.map(|k| format!("({}_calls_{k}, ", f.name)).collect::<Vec<_>>();
        while let Some(k) = (0..calls.len()).find(|&k| !done[k] && calls[k].calls.iter().all(|&c| done[c])) {
            let has = links(&mut calls[k].calls.iter().copied());
            out += &format!("\n    theorem {0}_calls_{k}: Native::LinkedCode(_, _, {1}, {program}) {{ Native::link({1}, {program}, Refl(), {2}(){3}) }}\n", f.name, calls[k].name, has.concat(), ")".repeat(has.len()));
            done[k] = true;
        }
        let has = links(&mut (0..f.answer.direct));
        out += &format!("\n    // Whoever links and loads the file and calls `{0}` gets what `{1}` returns.\n    theorem {0}_exported: Elf::Exported(file, b\"{0}\", rules, {0}_parts, {0}_native, {2}) {{ Elf::exported(written, {place}, rules, {0}_parts, {0}_native, {0}_code, Native::link({0}_native, {program}, Refl(), {3}(){4})) }}\n", f.name, f.path, f.answer.below.map_or("None".into(), |n| format!("Some({n})")), has.concat(), ")".repeat(has.len()));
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
                    let members: String = self.ways.iter().enumerate().filter_map(|(i, w)| Some(format!(" {} way{i};", w.1.first()?.c()))).collect();
                    format!("    uint64_t way;\n    union {{{members} }} value;\n")
                }
            }
        };
        Ok((own.clone(), format!("{own} {{\n{fields}}};\n")))
    }

    fn declaration(&self) -> String {
        let (result, own) = self.result().expect("tested before");
        let mut notes = vec![self.signature.clone()];
        let mut args = Vec::new();
        let mut taken = Vec::new();
        let (mut buffers, mut changed) = (0, Vec::new());
        for (i, p) in self.params.iter().enumerate() {
            for (j, t) in p.passed.iter().enumerate() {
                let own = if p.passed.len() == 1 { p.name.clone() } else { format!("{}_{j}", p.name) };
                let name = c_name(&own, i, &mut taken);
                match t {
                    Type::Bit => { notes.push(format!("{name} is 0 or 1.")); args.push(format!("uint64_t {name}")) }
                    Type::Word(_) => args.push(format!("{} {name}", t.c())),
                    Type::Buffer(_) => {
                        let writes = self.answer.wrote.contains(&buffers);
                        buffers += 1;
                        if writes { changed.push(name.clone()) }
                        args.push(format!("{}{}{name}", if writes { "" } else { "const " }, t.c()));
                        args.push(format!("uint64_t {}", c_name(&format!("{name}_length"), i, &mut taken)));
                    }
                }
            }
        }
        if buffers > 0 { notes.push("A length counts items, not bytes, and the caller has that many. An empty buffer can be NULL.".into()) }
        // Only a proof can be a parameter that isn't passed.
        let asked: Vec<_> = self.params.iter().filter(|p| p.passed.is_empty()).map(|p| p.text.as_str()).collect();
        if !asked.is_empty() { notes.push(format!("The caller has to make sure of this, since C passes no proofs: {}.", asked.join(", "))) }
        if !changed.is_empty() && buffers > 1 { notes.push(format!("Changes {}, which must not overlap any other buffer here.", changed.join(", "))) }
        // Lending gives the new value back as a part of the result.
        for p in self.params.iter().filter(|p| p.text.contains(": &mut ")) {
            notes.push(format!("{} is passed by value. Its new value is returned, after any other result.", p.name));
        }
        if self.ways.len() > 1 {
            let ways: Vec<_> = self.ways.iter().enumerate().map(|(i, w)| format!("{i} is {}{}", w.0, if w.1.is_empty() { "" } else { ", with a value" })).collect();
            notes.push(format!("{}: {}.", if own.is_empty() { "Returns the number of a constructor" } else { "`way` is the number of a constructor" }, ways.join("; ")));
        }
        // The call leaves the address to return to there, too.
        notes.push(match self.answer.below {
            Some(below) => format!("Uses {} bytes of stack.", 8 * (self.answer.own + below + 1)),
            None => "It calls itself, or something that it calls does. So the stack that it uses depends on the arguments.".into(),
        });
        if LIBC.split_whitespace().any(|name| name == self.name) {
            notes.push(format!("The C library has another `{}`. In a program with this one, nothing can use that one, and\n * the program needs -fno-builtin.", self.name))
        }
        let notes: String = notes.iter().map(|n| format!(" * {}\n", n.replace("*/", "* /").replace("/*", "/ *"))).collect();
        let args = if args.is_empty() { "void".into() } else { args.join(", ") };
        format!("\n/*\n{notes} */\n{own}{result} {}({args});\n", self.name)
    }
}

fn header(functions: &[Compiled<'_>]) -> String {
    let each: String = functions.iter().map(Compiled::declaration).collect();
    format!("/* Written by `heather build`. The calls follow the C convention of Linux on x86-64. */\n#pragma once\n#include <stdbool.h>\n#include <stdint.h>\n\n#ifdef __cplusplus\nextern \"C\" {{\n#endif\n{each}\n#ifdef __cplusplus\n}}\n#endif\n")
}
