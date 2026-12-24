//! `heather build` with the compiler that is written in Heather. The kernel
//! runs that compiler, and nothing here has to be right for the proof: this
//! writes a Heather module that says what the file is, and the kernel checks
//! it. The C header is the one output that no proof is about.
use super::*;
use heather_k1::{Decl, Fuel};
use heather_k1_modules::{Build, Client, Elaborated};
use heather_syntax_v2::{Ast, DeclId, Item, Surface, parse_file};

/// What the compiler assumes about the processor.
const TARGET: &str = "Compiling for x86-64 (x86-64-v1), which every 64-bit x86 processor since 2003 can run.";
/// What one proof by evaluation may take. The elaborator has the same limit.
const STEPS: u64 = 100_000_000;
/// The module that questions are asked in, and the one with the proof. No file
/// of a project has a space in its name.
const QUESTIONS: &str = "the questions";
const PROOF: &str = "the proof";

/// The modules that the proof is written with. Only the last is just for object files.
const LIBRARY: [&[&str]; 4] = [&["native", "native"], &["native", "forms"], &["native", "object", "outcome"], &["native", "object", "exported"]];

/// A value that fits in a register, or a buffer of them.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Type { Bit, Word(u32), Buffer(u32) }

/// A parameter in the source, and what a call passes for it. Proofs have nothing.
pub(crate) struct Param { name: String, pub text: String, pub passed: Vec<Type> }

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
    /// The buffers that it changes.
    wrote: Vec<u8>,
    pub code: Vec<u8>,
}

/// What the kernel is asked about: the files of some functions, and the
/// compiler in the library.
struct Questions {
    files: Vec<files::Source>,
    /// The module of each function.
    modules: Vec<String>,
    /// The imports that a question starts with.
    head: String,
}

impl Questions {
    fn new(roots: &files::Roots, exports: &[Export<'_>], library: &[&[&str]], keep_proof: bool) -> Result<Self, String> {
        let modules = library.iter()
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
        let mut imports: Vec<_> = library.iter().map(|m| m.join("::")).collect();
        for (_, name) in own_names { if !imports.contains(&name) { imports.push(name) } }
        let head = format!("import native::native::{{ Native }};\n{}", imports.iter().map(|m| format!("import {m};\n")).collect::<String>());
        imports.insert(0, "native::native".into());
        files.push(files::Source { path: QUESTIONS.into(), text: head.clone(), name: QUESTIONS.into(), imports, library: false });
        Ok(Self { files, modules, head })
    }

    /// Ask with the compiler and the functions at hand.
    fn ask<T>(&self, workspace: &Workspace, answer: impl FnOnce(&Client<'_>) -> io::Result<T>) -> Result<T, String> {
        // Most of these files are the proof that the compiler is right.
        if heather_k1_modules::unchecked(workspace.caches(), &self.files) > 100 {
            eprintln!("Checking the compiler, which is a part of the library, before its first use. This takes a minute or more, once.");
        }
        workspace.build(&self.files)?.with_client(QUESTIONS, answer).map_err(|e| e.to_string())
    }

    /// Let the kernel work out what the bytes of a function are.
    fn compile<'a>(&self, client: &Client<'_>, export: &Export<'a>, module: &str) -> io::Result<Compiled<'a>> {
        let refuse = |why: &str| io::Error::other((export.refuse)(&format!("cannot compile {}: {why}", export.name)));
        let path = format!("{module}::{}", export.name);
        let source = format!("{}namespace Trial {{\n    fn code → Native({path}) {{ by read }}\n    fn outcome → Nat {{ Native::outcome(code) }}\n}}\n", self.head);
        let file = self.files.iter().find(|f| f.name == *module).unwrap();
        let ast = parse_file(&file.text);
        let Some(id) = function(&ast, export.name) else {
            let near = files::nearest(export.name, ast.symbols.iter().copied().filter(|name| function(&ast, name).is_some()));
            let hint = near.map_or(String::new(), |near| format!("\nDid you mean `{}{near}`?", export.prefix));
            return Err(refuse(&format!("{} has no `fn` of this name, and only a function has code{hint}", files::label(&file.path))))
        };
        if is_spec(&ast, id) { return Err(refuse("it is a `spec fn`, which is only for proofs")) }
        let (signature, params) = source_of(&file.text, &ast, id);
        let mut trial = client.elaborate(&source).map_err(|e| refuse(&e.to_string()))?;
        // issues/native-reader-long-functions.md
        if trial.body(0).is_some_and(|body| wire::encode(&[Decl::Def { univ_params: 0, ty: Node::Nat.expr(), body: body.clone(), reducible: true }]).is_err()) {
            return Err(refuse("it is too long: what the reader makes of it is nested more deeply than a proof may be.\nSplit the function into shorter ones"))
        }
        let bytes = text(&mut trial, 1).map_err(|e| refuse(&e))?;
        let (wrote, code) = match &bytes[..] {
            [1, n, rest @ ..] => rest.split_at(*n as usize),
            [0, why @ ..] => return Err(refuse(&String::from_utf8_lossy(why))),
            _ => return Err(refuse("the compiler gave no answer")),
        };
        let shape = trial.body(0).and_then(|body| shape(&trial, body)).filter(|shape| shape.passed.len() == params.len())
            .ok_or_else(|| refuse("it isn't clear what a call passes"))?;
        let params = params.into_iter().zip(shape.passed).map(|((name, text), passed)| Param { name, text, passed }).collect();
        Ok(Compiled { name: short(export.name), path, signature, params, ways: shape.ways, wrote: wrote.to_vec(), code: code.to_vec() })
    }
}

/// The name without its namespaces.
pub(super) fn short(name: &str) -> &str { name.rsplit("::").next().unwrap() }

/// Compile one function, to call it. The proof isn't checked, so this is as
/// much as the kernel's word that the compiler gives these bytes.
pub(crate) fn one<'a>(workspace: &Workspace, roots: &files::Roots, export: &Export<'a>) -> Result<Compiled<'a>, String> {
    let questions = Questions::new(roots, std::slice::from_ref(export), &LIBRARY[..3], false)?;
    questions.ask(workspace, |client| questions.compile(client, export, &questions.modules[0]))
}

/// Compile the functions and check the proof about the file. Returns the
/// object file, the header and the proof.
pub(super) fn build(workspace: &Workspace, roots: &files::Roots, exports: &[Export<'_>], keep_proof: bool) -> Result<Output, String> {
    let mut questions = Questions::new(roots, exports, &LIBRARY, keep_proof)?;
    let (functions, object) = questions.ask(workspace, |client| {
        let mut functions = Vec::new();
        for (export, module) in exports.iter().zip(&questions.modules) {
            let compiled = questions.compile(client, export, module)?;
            compiled.result().map_err(|why| io::Error::other((export.refuse)(&format!("cannot compile {}: {why}", export.name))))?;
            functions.push(compiled);
        }
        let source = format!("{}namespace Trial {{\n    fn outcome → Nat {{ Elf::file_outcome({}) }}\n}}\n", questions.head, list(&functions));
        let object = text(&mut client.elaborate(&source)?, 0).map_err(io::Error::other)?;
        if object.is_empty() { return Err(io::Error::other("an object file can't hold these functions: their names or sizes don't fit")) }
        Ok((functions, object))
    })?;

    // Then have it check that they are, and what follows from that.
    let proof = proof(&questions.head, &functions, &object);
    let last = questions.files.last_mut().unwrap();
    (last.path, last.name, last.text) = (PROOF.into(), PROOF.into(), proof.clone());
    let checked: Build = workspace.build(&questions.files).map_err(|e| {
        match functions.iter().zip(exports).find(|(f, _)| e.contains(&format!("theorem {}_code", f.name))) {
            Some((f, export)) if e.contains("ran out of steps") => (export.refuse)(&format!("cannot compile {}: {}", export.name, too_long(&format!("this one with {} bytes of code", f.code.len())))),
            _ => format!("the kernel doesn't accept the proof about this file, which is a mistake in Heather:\n{e}"),
        }
    })?;
    drop(checked);
    Ok(Output { object, header: header(&functions), proof })
}

pub(super) struct Output { pub object: Vec<u8>, pub header: String, pub proof: String }

/// What was made, and what someone who uses it can rely on.
pub(super) fn report(names: &[&str]) -> String {
    let these = if names.len() == 1 { "the function in the object file does what the one in Heather says" } else { "the functions in the object file do what the ones in Heather say" };
    format!("{TARGET}\nProved: {these}, for all arguments. The header isn't proved, and\ndocs/trust-base.md lists what is assumed about the linker and the caller.")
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
            Item::Namespace(n, inner) => find(ast, inner, &format!("{scope}{}::", &ast[n.kind]), name),
            Item::Mutual(inner) => find(ast, inner, scope, name),
            Item::Fn(h, ..) => {
                let qualifier: String = heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| format!("{}::", &ast[n.kind])).collect();
                (format!("{scope}{qualifier}{}", &ast[h.name.kind]) == name).then_some(id)
            }
            _ => None,
        })
    }
    find(ast, &ast.roots, "", name)
}

/// Whether a function is a `spec fn`. One that is called by another function
/// isn't found: issues/spec-fn-in-compiled-code.md.
fn is_spec(ast: &Ast<'_>, id: DeclId) -> bool {
    ast.syntax.iter().any(|s| matches!(s, Surface::Modifier(of, word) if *of == id && ast[word.kind] == "spec"))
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
    let each: Vec<_> = functions.iter().map(|f| format!("Elf::Function::mk(b\"{}\", {})", f.name, literal(&f.code))).collect();
    format!("[{}]", each.join(", "))
}

fn proof(head: &str, functions: &[Compiled<'_>], object: &[u8]) -> String {
    let mut out = format!("// `heather build` wrote this together with an object file. It says what that file is, and\n// `heather check` proves it again.\n{head}\nnamespace Proof {{\n");
    for f in functions {
        out += &format!("    // `{0}` in the compiler's language, and its machine code.\n    fn {1}_native → Native({0}) {{ by read }}\n\n    theorem {1}_code: Native::bytes_for({1}_native) = Some({2}) {{ chain(Refl(), Refl()) }}\n\n", f.path, f.name, literal(&f.code));
    }
    out += &format!("    fn functions → List<Elf::Function> {{ {} }}\n\n    // The object file.\n    fn file → List<u8> {{ {} }}\n\n    theorem written: Elf::object(functions) = Some(file) {{ Elf::is_file_sound(Elf::object(functions), file, chain(Refl(), Refl())) }}\n", list(functions), literal(object));
    for (i, f) in functions.iter().enumerate() {
        let place = format!("{}Inl(Refl()){}", "Inr(".repeat(i), ")".repeat(i));
        let program = format!("Native::Program::with_native(Native::Program::empty(), {}_native)", f.name);
        out += &format!("\n    // Whoever links and loads the file and calls `{0}` gets what `{1}` returns.\n    theorem {0}_exported: Elf::Exported(file, b\"{0}\", {0}_native) {{ Elf::exported(written, {place}, {0}_native, {0}_code, {program}, Native::link({0}_native, {program}, Refl(), ())) }}\n", f.name, f.path);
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
                        let writes = self.wrote.contains(&buffers);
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
