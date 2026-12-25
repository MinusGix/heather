//! `heather owned FILE`: what a check of ownership would say about ordinary functions.
//!
//! **A trial, and no rule of the language.** It only prints. To take it back, delete this file, its line in
//! `dispatch` and its page in `help.rs`. What it is for: docs/language/ownership-in-the-source.md.
//!
//! The rule: *if a value is changed or given away under one name, no other name for it may be used after that.*
//! It works on the source. What a name means, and the type of an expression, are what an editor is told.
//!
//! - A value is *owned* if it lies in memory: a list, a block, or anything with one of these in it. Numbers are
//!   copied, and proofs and types are nothing.
//! - `let b := a;` is a second name for the same value. Both may be read.
//! - A call only reads an argument, or it takes it. That is found out from the function's code: it takes what it
//!   changes, returns, stores, or hands to something that takes it.
use super::{Args, diagnostic, project};
use heather_elab_v2_arena::InfoKind;
use heather_k1::hash::{HashMap, HashSet};
use heather_k1_lsp::nav::{Target, View, resolve_target};
use heather_k1_modules::editor::{CheckControl, EditorSession, Severity};
use heather_syntax_v2::{Arg, Ast, Binary, Binding, DeclId, Expr, ExprId, Header, Item, Mode, Node, PatId, Pattern, Span, Stmt, Surface, parse_file};
use std::{collections::{BTreeMap, BTreeSet}, path::{Path, PathBuf}};

/// A function, or whatever else has a name, by the file and where its name is.
type Def = (usize, u32);
/// A function for these types: whether what it is given for each of its generics is owned. `get` copies a number out of a
/// list, and takes an owned item with the list.
type Fun = (Def, Vec<Owns>);
/// A type as text, in a file, and what its generics are.
type PrintedType = (usize, String, Vec<(String, Owns)>);

struct File {
    path: PathBuf,
    text: &'static str,
    ast: Ast<'static>,
    session: Option<EditorSession>,
    /// Where the types of a declaration were asked for already.
    asked: HashSet<u32>,
    types: HashMap<(u32, u32), String>,
    targets: HashMap<u32, Option<(Def, String)>>,
    names: HashMap<u32, Named>,
    /// The generics of the sections around a declaration.
    around: HashMap<u32, Vec<String>>,
}

/// What stands at a name.
#[derive(Clone, Copy, Debug)]
enum Named { Fn(DeclId), Theorem, Type(DeclId), Ctor(DeclId, usize), Field(DeclId, usize) }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Owns { Yes, No, Proof, Unknown }

/// A part of a value.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Part { Named(String), Any }

/// Where a value lies: in the one that was made at `made`. In a loop the ones from earlier rounds are `older`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Place { made: u32, older: bool, path: Vec<Part> }

impl Place {
    fn at(made: u32) -> Self { Self { made, older: false, path: vec![] } }
    fn part(&self, part: Part) -> Self {
        let mut p = self.clone();
        // A path that gets longer in each round of a loop would never end.
        if p.path.len() < 6 { p.path.push(part) }
        p
    }
    /// What is left of `other`'s path below this place, if the two overlap. Empty if `other` lies around it.
    fn meets(&self, other: &Self) -> Option<Vec<Part>> {
        if (self.made, self.older) != (other.made, other.older) { return None }
        let same = |a: &Part, b: &Part| a == b || *a == Part::Any || *b == Part::Any;
        self.path.iter().zip(&other.path).all(|(a, b)| same(a, b)).then(|| self.path.get(other.path.len()..).unwrap_or_default().to_vec())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum What { Changed, Taken(Option<(Fun, usize)>, String), Stored, Returned }

/// What spoiled a value, and under which name.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Event { span: Span, what: What, name: String }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Use { Length, Read, Kept, Changed }

#[derive(Clone, Debug, PartialEq, Eq)]
struct Local {
    name: String,
    places: Vec<Place>,
    /// Which parts can't be used any more.
    spoiled: Vec<(Vec<Part>, Event)>,
    /// For a parameter: whether the function has it for good, or has to give it back.
    lent: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct State {
    locals: Vec<Local>,
    /// What lies in a value that was put together here: `Some(x)` has the place of `x` at its field.
    holds: Vec<(Place, Place)>,
    over: bool,
}

impl State {
    /// Where the value at this place really lies. An item of a `Buffer` is one of the list in it.
    fn found(&self, p: Place) -> Vec<Place> {
        let mut out = vec![];
        for (at, x) in &self.holds {
            if (at.made, at.older) != (p.made, p.older) || *x == p { continue }
            let same = |a: &Part, b: &Part| a == b || *a == Part::Any || *b == Part::Any;
            if !p.path.iter().zip(&at.path).all(|(a, b)| same(a, b)) { continue }
            let mut q = x.clone();
            match p.path.get(at.path.len()..) {
                Some(rest) => { if p.path[..at.path.len()].contains(&Part::Any) { q.path.push(Part::Any) } q.path.extend_from_slice(rest) }
                None if p.path.contains(&Part::Any) => q.path.push(Part::Any),
                None => continue,
            }
            q.path.truncate(6);
            if !out.contains(&q) { out.push(q) }
        }
        if out.is_empty() { vec![p] } else { out }
    }

    /// This place, and all that lies inside of it, with the way there.
    fn inside(&self, p: &Place) -> Vec<(Vec<Part>, Place)> {
        let mut out = vec![(vec![], p.clone())];
        let mut i = 0;
        while i < out.len() && out.len() < 64 {
            let (way, at) = out[i].clone();
            for (h, x) in &self.holds {
                if (h.made, h.older) == (at.made, at.older) && h.path.starts_with(&at.path) && !out.iter().any(|o| o.1 == *x) {
                    let mut way = way.clone();
                    way.extend_from_slice(&h.path[at.path.len()..]);
                    out.push((way, x.clone()))
                }
            }
            i += 1
        }
        out
    }

    fn all_inside(&self, places: &[Place]) -> Vec<Place> {
        let mut out = vec![];
        for x in places.iter().flat_map(|p| self.inside(p)) { if !out.contains(&x.1) { out.push(x.1) } }
        out
    }
}

/// The value of an expression: the places it may lie at, with the name it was found under, if there is one.
#[derive(Clone, Debug, Default)]
struct Value { places: Vec<Place>, under: Option<(usize, Vec<Part>)>, span: Option<Span> }

#[derive(Clone, Debug)]
struct Refusal { file: usize, function: String, fun: Fun, def: Def, used: Span, name: String, by: Event, how: Use }

/// What a function does with one of its explicit parameters, and where it takes it.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Does {
    Nothing,
    Reads,
    /// The result is the argument or a part of it, and nothing else happens to it.
    Gives(Span),
    Takes(Span, What),
    /// It is lent, and only numbers beside its lists and blocks are set. They are in registers, and each name has its own.
    Sets,
    Changes,
}

#[derive(Default)]
struct World {
    cache: PathBuf,
    files: Vec<File>,
    /// The files with a session, the one used last at the end.
    sessions: Vec<usize>,
    by_path: HashMap<PathBuf, usize>,
    /// Types by their last name.
    types: HashMap<String, Vec<(usize, DeclId, String)>>,
    /// Constructors by `Type::name`.
    makes: HashMap<String, Def>,
    owns: HashMap<(usize, DeclId, Vec<Owns>), Owns>,
    does: BTreeMap<Fun, Vec<Does>>,
    /// Those that are being looked at now.
    open: Vec<Fun>,
    texts: HashMap<PrintedType, Owns>,
    refusals: Vec<Refusal>,
    unknown: BTreeMap<String, usize>,
    unresolved: BTreeMap<String, usize>,
    /// Functions with expressions of which nothing is known.
    blind: BTreeMap<String, usize>,
    changed: bool,
    /// Whether the result of a function may be a view into its argument.
    views: bool,
}

const SESSIONS: usize = 6;
const NUMBERS: &[&str] = &["u8", "u16", "u32", "u64", "u128", "i8", "i16", "i32", "i64", "i128", "Bool", "Unit", "Nat", "ℕ", "Int", "ℤ", "BitVec", "Bits", "Char", "Empty", "Fin", "f64", "f32", "Lanes"];
const LOGIC: &[&str] = &["Exists", "∃", "Pi", "∀", "And", "Or", "Not", "¬", "Eq", "Heq", "Iff", "True", "False", "Mem"];

impl World {
    fn file(&mut self, path: &Path) -> Result<usize, String> {
        if let Some(&i) = self.by_path.get(path) { return Ok(i) }
        let text: &'static str = Box::leak(std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?.into_boxed_str());
        let ast = parse_file(text);
        let i = self.files.len();
        let mut names = HashMap::default();
        let mut types = vec![];
        names_in(&ast, &ast.roots, "", &mut names, &mut types);
        for (&at, &n) in &names {
            if let Named::Ctor(id, k) = n && let Item::Inductive(h, _, cs) = &ast[id].kind.item { self.makes.insert(format!("{}::{}", ast[h.name.kind], ast[cs[k].kind.name.kind]), (i, at)); }
        }
        for (name, id) in types { self.types.entry(name.rsplit("::").next().unwrap().to_owned()).or_default().push((i, id, name)) }
        let mut around = HashMap::default();
        sections(&ast, &ast.roots, &[], &mut around);
        self.files.push(File { around, path: path.to_owned(), text, ast, session: None, asked: HashSet::default(), types: HashMap::default(), targets: HashMap::default(), names });
        self.by_path.insert(path.to_owned(), i);
        Ok(i)
    }

    /// Check the file, so that one can ask what its parts mean.
    fn session(&mut self, f: usize) -> Result<(), String> {
        self.sessions.retain(|&g| g != f);
        self.sessions.push(f);
        if self.files[f].session.is_some() { return Ok(()) }
        // Each has the declarations of all that it imports.
        if self.sessions.len() > SESSIONS { let old = self.sessions.remove(0); self.files[old].session = None; }
        let (path, text) = (self.files[f].path.clone(), self.files[f].text);
        let roots = project::alone(path.parent().unwrap())?;
        let mut session = EditorSession::default();
        let found = session.check(&self.cache, &path, text, &roots, &BTreeMap::new(), &BTreeSet::new(), &CheckControl::default(), &mut |_| {});
        if let Some(d) = found.diagnostics.iter().find(|d| d.severity == Severity::Error) { return Err(format!("{}: it has an error: {}", path.display(), d.message)) }
        for source in session.upstream_sources().iter().map(|s| s.path.clone()).collect::<Vec<_>>() { self.file(&source)?; }
        self.files[f].session = Some(session);
        Ok(())
    }

    /// The printed type of what stands there.
    fn type_at(&mut self, f: usize, span: Span) -> Option<String> {
        if let Some(ty) = self.files[f].types.get(&(span.start, span.end)) { return Some(ty.clone()) }
        let file = &mut self.files[f];
        if !file.types.contains_key(&(span.start, span.end)) {
            let root = file.ast.roots.iter().copied().find(|&r| file.ast[r].span.start <= span.start && span.end <= file.ast[r].span.end)?;
            let mut at = root;
            // A namespace is taken apart, and each declaration in it is asked for alone.
            while let Item::Namespace(_, inside) = &file.ast[at].kind.item {
                at = inside.iter().copied().find(|&r| file.ast[r].span.start <= span.start && span.end <= file.ast[r].span.end)?;
            }
            let start = file.ast[at].span.start;
            if file.asked.insert(start) {
                self.session(f).ok()?;
                let file = &mut self.files[f];
                for item in file.session.as_mut()?.info_at(file.text, start, &Default::default()).iter() {
                    let Some(ty) = &item.ty else { continue };
                    let key = (item.span.start, item.span.end);
                    match item.kind {
                        InfoKind::Inferred => { file.types.insert(key, ty.clone()); }
                        InfoKind::Expected => { file.types.entry(key).or_insert_with(|| ty.clone()); }
                        _ => {}
                    }
                }
            }
        }
        self.files[f].types.get(&(span.start, span.end)).cloned()
    }

    /// What a name in the source means. The text is its whole name.
    fn target(&mut self, f: usize, at: u32) -> Option<(Def, String)> {
        if let Some(found) = self.files[f].targets.get(&at) { return found.clone() }
        self.session(f).ok()?;
        // This asks for the items of the declaration, which are kept by the session.
        let found = {
            let file = &mut self.files[f];
            let (text, path) = (file.text, file.path.clone());
            let session = file.session.as_mut()?;
            let items = session.info_at(text, at, &Default::default());
            resolve_target(View { path: &path, source: text, items: &items, session }, at)
        };
        let found = match found {
            Some(Target::Global { path, def_span, qualified, .. }) => self.file(&path).ok().map(|g| ((g, def_span.start), qualified)),
            _ => None,
        };
        self.files[f].targets.insert(at, found.clone());
        found
    }

    /// The compiler's own files speak of programs, and don't run in them.
    fn describes(&self, f: usize) -> bool { let path = self.files[f].path.to_string_lossy(); path.contains("/lib/native/") && !path.contains("/examples/") }

    fn named(&self, def: Def) -> Option<Named> { self.files[def.0].names.get(&def.1).copied() }

    // # Which types are owned

    fn owns_text(&mut self, f: usize, ty: &str, known: &HashMap<String, Owns>) -> Owns {
        let mut generics: Vec<_> = known.iter().map(|(n, o)| (n.clone(), *o)).collect();
        generics.sort();
        let key = (f, ty.to_owned(), generics);
        if let Some(&o) = self.texts.get(&key) { return o }
        let found = self.owns_new_text(f, ty, known);
        self.texts.insert(key, found);
        found
    }

    /// A printed type as a tree.
    fn type_tree(ty: &str) -> Option<(Ast<'static>, ExprId)> {
        let ast = parse_file(Box::leak(format!("fn t(x: {ty}) → Unit {{ () }}\n").into_boxed_str()));
        let Item::Fn(h, _, _) = &ast[*ast.roots.first()?].kind.item else { return None };
        let e = h.params.first()?.kind.ty;
        ast.errors.is_empty().then_some((ast, e))
    }

    fn owns_new_text(&mut self, f: usize, ty: &str, known: &HashMap<String, Owns>) -> Owns {
        let Some((ast, e)) = Self::type_tree(ty) else { return self.unknown_type(ty) };
        let found = self.owns(f, &ast, e, known, &mut vec![]);
        if found == Owns::Unknown { self.unknown_type(ty) } else { found }
    }

    /// What the generics of a function are, from the type of an argument: `List<A>` beside `List<u8>`.
    fn unify(&mut self, f: usize, ast: &Ast<'static>, want: ExprId, got: (&Ast<'static>, ExprId), known: &HashMap<String, Owns>, found: &mut HashMap<String, Owns>) {
        let (gast, got) = got;
        if let Expr::Group(x) = &ast[want].kind { return self.unify(f, ast, *x, (gast, got), known, found) }
        if let Expr::Group(x) = &gast[got].kind { return self.unify(f, ast, want, (gast, *x), known, found) }
        if let Some(("RefMut", [x])) = head_of(ast, want) { return self.unify(f, ast, x.kind.value, (gast, got), known, found) }
        if let Expr::Path(p) = &ast[want].kind && let [n] = p.as_slice() && let Some(o) = found.get(ast[n.kind]) {
            if *o == Owns::Unknown { let o = self.owns(f, gast, got, known, &mut vec![]); found.insert(ast[n.kind].to_owned(), o); }
            return
        }
        fn parts(ast: &Ast<'_>, e: ExprId, out: &mut Vec<ExprId>) -> Option<String> {
            match &ast[e].kind {
                Expr::Path(p) => Some(ast[p.last()?.kind].to_owned()),
                Expr::Generic(h, args, _) | Expr::Call(h, args) => { let name = parts(ast, *h, out); out.extend(args.iter().map(|a| a.kind.value)); name }
                Expr::Binary(Binary::Arrow, a, b) => { out.extend([*a, *b]); Some("→".into()) }
                _ => None,
            }
        }
        let (mut a, mut b) = (vec![], vec![]);
        let (x, y) = (parts(ast, want, &mut a), parts(gast, got, &mut b));
        if x.is_some() && x == y { for (a, b) in a.into_iter().zip(b) { self.unify(f, ast, a, (gast, b), known, found) } }
    }

    fn unknown_type(&mut self, ty: &str) -> Owns {
        *self.unknown.entry(ty.chars().take(100).collect()).or_default() += 1;
        Owns::Unknown
    }

    fn owns(&mut self, f: usize, ast: &Ast<'static>, e: ExprId, known: &HashMap<String, Owns>, open: &mut Vec<(usize, DeclId)>) -> Owns {
        let either = |a: Owns, b: Owns| match (a, b) { (Owns::Yes, _) | (_, Owns::Yes) => Owns::Yes, (Owns::Unknown, _) | (_, Owns::Unknown) => Owns::Unknown, _ => Owns::No };
        match &ast[e].kind {
            Expr::Group(x) => self.owns(f, ast, *x, known, open),
            Expr::Binary(Binary::Mul, a, b) => { let (a, b) = (self.owns(f, ast, *a, known, open), self.owns(f, ast, *b, known, open)); either(a, b) }
            // A function is code. With a proof as its argument it is its result.
            Expr::Binary(Binary::Arrow, a, b) => match self.owns(f, ast, *b, known, open) {
                Owns::Proof => Owns::Proof,
                o => if self.owns(f, ast, *a, known, open) == Owns::Proof { o } else { Owns::No },
            },
            Expr::Binary(..) | Expr::Unary(..) => Owns::Proof,
            Expr::Sort(_) | Expr::InferredSort | Expr::Lambda(..) | Expr::Nat(_) | Expr::Hole(_) => Owns::No,
            Expr::Tuple(xs) => xs.iter().fold(Owns::No, |o, &x| either(o, self.owns(f, ast, x, known, open))),
            Expr::Block(_, Some(x)) => self.owns(f, ast, *x, known, open),
            Expr::Path(p) => self.owns_head(f, &p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"), vec![], known, open),
            // `A(x)` and `A<X>(x)` have numbers there, and types in the angles.
            Expr::Generic(h, args, _) => {
                let args: Vec<_> = args.iter().map(|a| self.owns(f, ast, a.kind.value, known, open)).collect();
                match &ast[*h].kind { Expr::Path(p) => self.owns_head(f, &p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"), args, known, open), _ => Owns::Unknown }
            }
            Expr::Call(h, args) => match &ast[*h].kind {
                Expr::Path(p) if p.len() == 1 && matches!(ast[p[0].kind], "RefMut" | "×" | "⊕" | "View") => args.iter().fold(Owns::No, |o, a| either(o, self.owns(f, ast, a.kind.value, known, open))),
                _ => self.owns(f, ast, *h, known, open),
            },
            // `o.IsSome()`: a proposition about `o`.
            Expr::Project(_, n) if self.types.contains_key(ast[n.kind]) => self.owns_head(f, ast[n.kind], vec![], &HashMap::default(), open),
            _ => Owns::Unknown,
        }
    }

    fn owns_head(&mut self, f: usize, name: &str, args: Vec<Owns>, known: &HashMap<String, Owns>, open: &mut Vec<(usize, DeclId)>) -> Owns {
        let short = name.rsplit("::").next().unwrap();
        if let Some(&o) = known.get(name) { return o }
        if NUMBERS.contains(&short) || matches!(name, "Type" | "Sort" | "Prop") { return Owns::No }
        if LOGIC.contains(&short) { return Owns::Proof }
        let mut found: Vec<_> = self.types.get(short).into_iter().flatten().filter(|x| x.2 == name || x.2.ends_with(&format!("::{name}"))).cloned().collect();
        if found.len() > 1 && found.iter().any(|x| x.0 == f) { found.retain(|x| x.0 == f) }
        if found.len() > 1 && found.iter().any(|x| x.2 == name) { found.retain(|x| x.2 == name) }
        // A name that is nowhere is a type of its own that the function was given: `A`, `W`. It can be anything.
        let Some((g, id, _)) = found.first().cloned() else { return if name.contains("::") { Owns::Unknown } else { Owns::Yes } };
        if found.len() > 1 {
            let all: BTreeSet<_> = found.iter().map(|x| self.owns_decl(x.0, x.1, args.clone(), open) as u8).collect();
            if all.len() > 1 { return Owns::Unknown }
        }
        self.owns_decl(g, id, args, open)
    }

    fn owns_decl(&mut self, g: usize, id: DeclId, args: Vec<Owns>, open: &mut Vec<(usize, DeclId)>) -> Owns {
        let key = (g, id, args);
        if let Some(&o) = self.owns.get(&key) { return o }
        // It has itself inside, so it lies in memory.
        if open.contains(&(g, id)) { return Owns::Yes }
        open.push((g, id));
        let ast = self.files[g].ast.clone();
        let params = |h: &Header| {
            let types: Vec<_> = h.params.iter().filter(|p| p.kind.generic || p.kind.mode == Mode::Explicit || p.kind.mode == Mode::Annotated).collect();
            types.iter().enumerate().map(|(i, p)| (ast[p.kind.name.kind].to_owned(), key.2.get(i).copied().unwrap_or(Owns::No))).collect::<HashMap<_, _>>()
        };
        let mut fields = vec![];
        let (known, whole) = match &ast[id].kind.item {
            Item::Struct(h, _, fs) => { fields.extend(fs.iter().map(|f| f.kind.value)); (params(h), None) }
            Item::Inductive(h, sort, cs) => {
                fields.extend(cs.iter().flat_map(|c| c.kind.params.iter().map(|p| p.kind.ty)));
                (params(h), sort.filter(|&s| is_sort(&ast, s)).map(|_| Owns::Proof))
            }
            Item::Coinductive(h, ..) => (params(h), Some(Owns::Yes)),
            Item::Fn(h, result, body) => (params(h), if is_sort(&ast, *result) { Some(Owns::Proof) } else { fields.push(*body); None }),
            _ => (HashMap::default(), Some(Owns::Unknown)),
        };
        let mut result = whole.unwrap_or(Owns::No);
        if whole.is_none() {
            for x in fields {
                match self.owns(g, &ast, x, &known, open) { Owns::Yes => { result = Owns::Yes; break } Owns::Unknown => result = Owns::Unknown, _ => {} }
            }
        }
        open.pop();
        if open.is_empty() { self.owns.insert(key, result); }
        result
    }

    // # Functions

    /// What a function does with its explicit parameters.
    fn does(&mut self, fun: &Fun) -> Vec<Does> {
        if let Some(d) = self.does.get(fun) { return d.clone() }
        let def = fun.0;
        let Some(Named::Fn(id)) = self.named(def) else { return vec![] };
        let ast = &self.files[def.0].ast;
        let Item::Fn(h, _, _) = &ast[id].kind.item else { return vec![] };
        let first: Vec<_> = h.params.iter().filter(|p| explicit(p.kind.mode)).map(|p| if lent(ast, p.kind.ty) { Does::Sets } else { Does::Reads }).collect();
        self.does.insert(fun.clone(), first.clone());
        self.changed = true;
        self.look(fun);
        self.does[fun].clone()
    }

    /// The generics of a function, and whether each is a type and not a number.
    fn generics(&self, f: usize, id: DeclId, h: &Header) -> Vec<String> {
        let ast = &self.files[f].ast;
        self.files[f].around[&id.0].iter().cloned().chain(h.params.iter().filter(|p| !explicit(p.kind.mode) || p.kind.generic).map(|p| ast[p.kind.name.kind].to_owned())).collect()
    }

    /// Go through a function once, with what is known of the others.
    fn look(&mut self, fun: &Fun) {
        let def = fun.0;
        let Some(Named::Fn(id)) = self.named(def) else { return };
        if self.open.contains(fun) { return }
        self.open.push(fun.clone());
        {
            let ast = self.files[def.0].ast.clone();
            if let Item::Fn(h, result, body) = &ast[id].kind.item {
                let function = ast[h.name.kind].to_owned();
                let known = self.generics(def.0, id, h).into_iter().zip(fun.1.iter().copied().chain(std::iter::repeat(Owns::Yes))).collect();
                let mut walk = Walk { w: self, f: def.0, def, fun, known, ast: &ast, function, params: HashMap::default(), ways_out: vec![], taken: HashMap::default(), given: HashMap::default(), quiet: 0 };
                walk.function(h, *result, *body);
            }
        }
        self.open.pop();
    }
}

fn explicit(mode: Mode) -> bool { matches!(mode, Mode::Explicit | Mode::Mut) }

fn is_sort(ast: &Ast<'_>, e: ExprId) -> bool {
    match &ast[e].kind {
        Expr::Group(x) => is_sort(ast, *x),
        Expr::Sort(None) => true,
        Expr::Path(p) => matches!(ast[p.last().unwrap().kind], "Sort" | "Prop"),
        Expr::Binary(Binary::Arrow, _, b) => is_sort(ast, *b),
        _ => false,
    }
}

/// Whether what it returns is a type or a proposition, so that it is never run.
fn makes_types(ast: &Ast<'_>, e: ExprId) -> bool {
    match &ast[e].kind {
        Expr::Group(x) => makes_types(ast, *x),
        Expr::Sort(_) => true,
        Expr::Path(p) => matches!(ast[p.last().unwrap().kind], "Sort" | "Prop" | "Type"),
        Expr::Binary(Binary::Arrow, _, b) => makes_types(ast, *b),
        _ => false,
    }
}

fn head_of<'a>(ast: &'a Ast<'_>, e: ExprId) -> Option<(&'a str, &'a [Node<Arg>])> {
    match &ast[e].kind {
        Expr::Call(h, args) => match &ast[*h].kind { Expr::Path(p) if p.len() == 1 => Some((ast[p[0].kind], args)), _ => None },
        _ => None,
    }
}

fn lent(ast: &Ast<'_>, e: ExprId) -> bool {
    match &ast[e].kind { Expr::Group(x) => lent(ast, *x), _ => head_of(ast, e).is_some_and(|h| h.0 == "RefMut") }
}

fn sections(ast: &Ast<'_>, ids: &[DeclId], outside: &[String], out: &mut HashMap<u32, Vec<String>>) {
    for &id in ids {
        out.insert(id.0, outside.to_vec());
        if let Item::Namespace(_, inside) | Item::Mutual(inside) = &ast[id].kind.item {
            let mut all = outside.to_vec();
            for x in &ast.syntax { if let Surface::Section(d, ps) = x && *d == id { all.extend(ps.iter().filter(|p| !explicit(p.kind.mode) || p.kind.generic).map(|p| ast[p.kind.name.kind].to_owned())) } }
            sections(ast, inside, &all, out)
        }
    }
}

/// A name with what is written before it, as in `fn Answer::Less`.
fn whole_name(ast: &Ast<'_>, scope: &str, h: &Header) -> String {
    let before = ast.syntax.iter().find_map(|x| match x { Surface::Qualifier(n, parts) if *n == h.name => Some(parts), _ => None });
    format!("{scope}{}{}", before.into_iter().flatten().map(|p| format!("{}::", ast[p.kind])).collect::<String>(), ast[h.name.kind])
}

fn names_in(ast: &Ast<'_>, ids: &[DeclId], scope: &str, names: &mut HashMap<u32, Named>, types: &mut Vec<(String, DeclId)>) {
    for &id in ids {
        match &ast[id].kind.item {
            Item::Namespace(n, inside) => names_in(ast, inside, &format!("{scope}{}::", ast[n.kind]), names, types),
            Item::Mutual(inside) => names_in(ast, inside, scope, names, types),
            Item::Fn(h, result, _) => {
                names.insert(h.name.span.start, Named::Fn(id));
                if makes_types(ast, *result) { types.push((whole_name(ast, scope, h), id)) }
            }
            Item::Theorem(h, ..) | Item::Axiom(h, _) => { names.insert(h.name.span.start, Named::Theorem); }
            Item::Inductive(h, _, cs) => {
                names.insert(h.name.span.start, Named::Type(id));
                types.push((whole_name(ast, scope, h), id));
                for (i, c) in cs.iter().enumerate() { names.insert(c.kind.name.span.start, Named::Ctor(id, i)); }
            }
            Item::Struct(h, _, fs) | Item::Coinductive(h, _, fs) => {
                names.insert(h.name.span.start, Named::Type(id));
                types.push((whole_name(ast, scope, h), id));
                for (i, f) in fs.iter().enumerate() { names.insert(f.kind.name.span.start, Named::Field(id, i)); }
            }
            _ => {}
        }
    }
}

/// What a call hands over: how each argument is used.
struct Callee { def: Option<Def>, fun: Option<Fun>, fields: Vec<String>, name: String, does: Vec<Does>, types: Vec<Owns> }

struct Walk<'a> {
    w: &'a mut World,
    f: usize,
    def: Def,
    fun: &'a Fun,
    known: HashMap<String, Owns>,
    ast: &'a Ast<'static>,
    function: String,
    /// Parameters by where their value is made.
    params: HashMap<u32, usize>,
    ways_out: Vec<State>,
    taken: HashMap<usize, (Span, What)>,
    given: HashMap<usize, Span>,
    /// In the first rounds of a loop nothing is said yet.
    quiet: usize,
}

impl Walk<'_> {
    fn function(&mut self, h: &Header, result: ExprId, body: ExprId) {
        let mut s = State::default();
        let mut i = 0;
        for p in &h.params {
            let is = explicit(p.kind.mode);
            let owned = self.owned_name(p.kind.name.span);
            let made = p.kind.name.span.start;
            let places = if owned { vec![Place::at(made)] } else { vec![] };
            if is && owned { self.params.insert(made, i); }
            s.locals.push(Local { name: self.ast[p.kind.name.kind].to_owned(), places, spoiled: vec![], lent: is && lent(self.ast, p.kind.ty) });
            if is { i += 1 }
        }
        let v = self.eval(&mut s, body);
        let known = self.known.clone();
        if matches!(self.w.owns(self.f, self.ast, result, &known, &mut vec![]), Owns::No | Owns::Proof) { self.read(&mut s, &v) } else {
            let before = self.taken.clone();
            self.take(&mut s, &v, What::Returned, self.ast[body].span);
            for (i, x) in std::mem::replace(&mut self.taken, before) { if !self.taken.contains_key(&i) { self.given.insert(i, x.0); } }
        }
        // What was lent has to be whole again.
        self.ways_out.push(s);
        let end = Span { start: self.ast[body].span.end.saturating_sub(1), end: self.ast[body].span.end };
        for s in std::mem::take(&mut self.ways_out).iter().filter(|s| !s.over) {
            for l in s.locals.iter().filter(|l| l.lent) {
                if let Some((_, by)) = l.spoiled.first() { self.refuse(end, &l.name, by, Use::Kept) }
            }
        }
        let mut does = self.w.does.get(self.fun).cloned().unwrap_or_default();
        for (&i, (span, what)) in &self.taken {
            match does.get_mut(i) {
                Some(d @ (Does::Reads | Does::Gives(_))) => { *d = Does::Takes(*span, what.clone()); self.w.changed = true }
                Some(d @ Does::Sets) => { *d = Does::Changes; self.w.changed = true }
                _ => {}
            }
        }
        for (&i, span) in &self.given { if let Some(d) = does.get_mut(i) && *d == Does::Reads { *d = Does::Gives(*span); self.w.changed = true } }
        self.w.does.insert(self.fun.clone(), does);
    }

    fn refuse(&mut self, used: Span, name: &str, by: &Event, how: Use) {
        if self.quiet > 0 { return }
        let new = Refusal { file: self.f, function: self.function.clone(), fun: self.fun.clone(), def: self.def, used, name: name.to_owned(), by: by.clone(), how };
        match self.w.refusals.iter_mut().find(|r| r.file == new.file && r.used == used && r.name == name) {
            Some(r) => if r.how < how { r.how = how },
            None => self.w.refusals.push(new),
        }
    }

    fn owned_name(&mut self, span: Span) -> bool { self.w.type_at(self.f, span).is_some_and(|ty| self.w.owns_text(self.f, &ty, &self.known) == Owns::Yes) }

    fn owns(&mut self, e: ExprId) -> Owns {
        let Some(ty) = self.w.type_at(self.f, self.ast[e].span) else {
            let line = self.w.files[self.f].text[..self.ast[e].span.start as usize].matches('\n').count() + 1;
            let shown: String = self.w.files[self.f].text[self.ast[e].span.start as usize..self.ast[e].span.end as usize].split_whitespace().collect::<Vec<_>>().join(" ").chars().take(50).collect();
            let what = format!("`{shown}` ({}:{line})", self.w.files[self.f].path.file_name().unwrap().to_string_lossy());
            if self.quiet == 0 { *self.w.blind.entry(what).or_default() += 1 }
            return Owns::Unknown
        };
        self.w.owns_text(self.f, &ty, &self.known)
    }

    fn local(&self, s: &State, name: &str) -> Option<usize> { s.locals.iter().rposition(|l| l.name == name) }

    // # Uses

    /// Look whether this value may be used. If not, go on as if a copy had been made, so that one mistake is told once.
    fn alive(&mut self, s: &mut State, v: &Value, how: Use) -> bool {
        let (Some((i, path)), Some(span)) = (&v.under, v.span) else { return true };
        let l = &s.locals[*i];
        let same = |a: &Part, b: &Part| a == b || *a == Part::Any || *b == Part::Any;
        if let Some((_, by)) = l.spoiled.iter().find(|(p, _)| p.iter().zip(path).all(|(a, b)| same(a, b))) {
            let (by, name) = (by.clone(), l.name.clone());
            self.refuse(span, &name, &by, how);
            let copy = self.fresh_if(s, true, span);
            (s.locals[*i].places, s.locals[*i].spoiled) = (copy.places, vec![]);
            return false
        }
        true
    }

    /// This place gets another value, and nothing is written inside of the old one. So who has that, or a part of it, has it
    /// alone from now on. A name for something around the place is spoiled.
    fn replace(&mut self, s: &mut State, places: &[Place], but: Option<usize>, by: &Event) {
        for p in places {
            // Which item of a list it is isn't known.
            if p.path.last() != Some(&Part::Any) {
                let made = by.span.start.wrapping_mul(31).wrapping_add(by.span.end) | 3 << 30;
                for (i, l) in s.locals.iter_mut().enumerate() {
                    if Some(i) == but { continue }
                    for q in &mut l.places {
                        if (q.made, q.older) == (p.made, p.older) && q.path.starts_with(&p.path) { *q = Place { made, older: false, path: q.path[p.path.len()..].to_vec() } }
                    }
                }
            }
        }
        self.spoil(s, places, but, by)
    }

    /// All other names for these places are spoiled, and `but` isn't.
    fn spoil(&mut self, s: &mut State, places: &[Place], but: Option<usize>, by: &Event) {
        let known: Vec<Vec<_>> = s.locals.iter().map(|l| l.places.iter().flat_map(|q| s.inside(q)).collect()).collect();
        for (i, l) in s.locals.iter_mut().enumerate() {
            if Some(i) == but { continue }
            for (way, q) in &known[i] {
                for p in places {
                    if let Some(rest) = p.meets(q) {
                        let rest: Vec<_> = way.iter().cloned().chain(rest).collect();
                        if !l.spoiled.iter().any(|(x, _)| rest.starts_with(x)) { l.spoiled.push((rest, by.clone())) }
                    }
                }
            }
        }
        for p in places {
            if let Some(&i) = self.params.get(&p.made) && !p.older { self.taken.entry(i).or_insert((by.span, by.what.clone())); }
        }
    }

    fn called(&self, s: &State, v: &Value) -> String { v.under.as_ref().map_or_else(String::new, |u| s.locals[u.0].name.clone()) }

    fn read(&mut self, s: &mut State, v: &Value) { self.alive(s, v, Use::Read); }

    fn take(&mut self, s: &mut State, v: &Value, what: What, span: Span) {
        // A copy is given away whole, and the name has the old value.
        if !self.alive(s, v, Use::Kept) || v.places.is_empty() { return }
        let by = Event { span, what, name: self.called(s, v) };
        let places = s.all_inside(&v.places);
        self.spoil(s, &places, None, &by);
    }

    fn change(&mut self, s: &mut State, v: &Value, span: Span) {
        if !self.alive(s, v, Use::Changed) || v.places.is_empty() { return }
        let by = Event { span, what: What::Changed, name: self.called(s, v) };
        let places = s.all_inside(&v.places);
        self.spoil(s, &places, v.under.as_ref().map(|u| u.0), &by);
    }

    fn fresh(&mut self, s: &mut State, e: ExprId) -> Value {
        let owned = self.owns(e) == Owns::Yes;
        self.fresh_if(s, owned, self.ast[e].span)
    }

    fn fresh_if(&mut self, s: &mut State, owned: bool, span: Span) -> Value {
        if !owned { return Value::default() }
        // Several expressions can begin at one place, so where it ends says which it is.
        let made = span.start.wrapping_mul(31).wrapping_add(span.end) | 1 << 31;
        for l in &mut s.locals { for p in &mut l.places { if p.made == made { p.older = true } } }
        for (a, b) in &mut s.holds { for p in [a, b] { if p.made == made { p.older = true } } }
        s.holds.dedup();
        Value { places: vec![Place::at(made)], under: None, span: Some(span) }
    }

    fn part(&self, s: &State, v: &Value, part: Part, span: Span) -> Value {
        Value {
            places: v.places.iter().flat_map(|p| s.found(p.part(part.clone()))).collect(),
            under: v.under.clone().map(|(i, mut p)| { p.push(part); (i, p) }),
            span: Some(span),
        }
    }

    fn bind(&mut self, s: &mut State, name: &str, v: &Value) { s.locals.push(Local { name: name.to_owned(), places: v.places.clone(), spoiled: vec![], lent: false }) }

    // # Ways that meet

    fn join(a: State, b: State) -> State {
        if a.over { return b }
        if b.over { return a }
        let mut out = a;
        for h in b.holds { if !out.holds.contains(&h) { out.holds.push(h) } }
        for (l, m) in out.locals.iter_mut().zip(b.locals) {
            for p in m.places { if !l.places.contains(&p) { l.places.push(p) } }
            for x in m.spoiled { if !l.spoiled.iter().any(|y| x.0.starts_with(&y.0)) { l.spoiled.push(x) } }
        }
        out
    }

    /// A body that runs again and again: until nothing is added.
    fn rounds(&mut self, s: &mut State, mut body: impl FnMut(&mut Self, &mut State)) {
        self.quiet += 1;
        for _ in 0..5 {
            let mut t = s.clone();
            body(self, &mut t);
            t.locals.truncate(s.locals.len());
            let next = Self::join(s.clone(), t);
            if next == *s { break }
            *s = next;
        }
        self.quiet -= 1;
        let mut t = s.clone();
        body(self, &mut t);
        t.locals.truncate(s.locals.len());
        *s = Self::join(s.clone(), t);
    }

    // # Patterns

    fn pattern(&mut self, s: &mut State, p: PatId, v: &Value) {
        let node = &self.ast[p];
        match &node.kind {
            Pattern::Path(path, None) if path.len() == 1 => {
                let name = self.ast[path[0].kind];
                // `None` is a constructor, and nothing is bound.
                if name.chars().next().is_some_and(char::is_uppercase) { return }
                self.bind(s, name, v)
            }
            Pattern::Path(path, Some(inner)) => {
                let head = self.ast[path.last().unwrap().kind];
                for (i, &q) in inner.iter().enumerate() { let w = self.part(s, v, Part::Named(format!("{head}.{i}")), node.span); self.pattern(s, q, &w) }
            }
            Pattern::Tuple(inner) => for (i, &q) in inner.iter().enumerate() {
                // `(a, b, c)` is `(a, (b, c))`, and `.fst` and `.snd` are its parts.
                let mut w = v.clone();
                for _ in 0..i { w = self.part(s, &w, Part::Named("snd".into()), node.span) }
                if i + 1 < inner.len() { w = self.part(s, &w, Part::Named("fst".into()), node.span) }
                self.pattern(s, q, &w)
            },
            Pattern::Field(name, q) => { let w = self.part(s, v, Part::Named(self.ast[name.kind].to_owned()), node.span); self.pattern(s, *q, &w) }
            _ => {}
        }
    }

    // # Calls

    /// `given` are the arguments that aren't named, with what is before the dot.
    fn callee(&mut self, f: ExprId, angles: &[Node<Arg>], given: &[ExprId]) -> Option<Callee> {
        let at = match &self.ast[f].kind {
            Expr::Generic(g, ..) | Expr::Universes(g, _) | Expr::Group(g) => return self.callee(*g, angles, given),
            Expr::Path(p) => p.last()?.span.start,
            Expr::Project(_, n) => n.span.start,
            _ => return None,
        };
        let ast = self.ast;
        let by_name = || match &ast[f].kind { Expr::Path(p) if let [.., t, n] = p.as_slice() => { let name = format!("{}::{}", ast[t.kind], ast[n.kind]); self.w.makes.get(&name).map(|&d| (d, name)) } _ => None };
        // The editor isn't told what a function calls inside of itself.
        let own = || match &ast[f].kind { Expr::Project(_, n) if ast[n.kind] == self.function => Some((self.def, self.function.clone())), _ => None };
        let by_name = by_name().or_else(own);
        let (def, name) = self.w.target(self.f, at).or(by_name)?;
        let file = &self.w.files[def.0];
        match self.w.named(def)? {
            Named::Fn(id) => {
                let ast = file.ast.clone();
                let Item::Fn(h, _, _) = &ast[id].kind.item else { return None };
                let names = self.w.generics(def.0, id, h);
                let own = names.len() - names.iter().rev().take_while(|n| h.params.iter().any(|p| ast[p.kind.name.kind] == **n)).count();
                let mut found: HashMap<_, _> = names.iter().map(|n| (n.clone(), Owns::Unknown)).collect();
                for (n, a) in names.iter().skip(own).zip(angles) { let o = self.w.owns(self.f, self.ast, a.kind.value, &self.known, &mut vec![]); found.insert(n.clone(), o); }
                for (p, &e) in h.params.iter().filter(|p| explicit(p.kind.mode)).zip(given) {
                    let e = match head_of(self.ast, e) { Some(("RefMut", [a])) => a.kind.value, _ => e };
                    if let Some((tree, t)) = self.w.type_at(self.f, self.ast[e].span).and_then(|ty| World::type_tree(&ty)) { self.w.unify(self.f, &ast, p.kind.ty, (&tree, t), &self.known, &mut found) }
                }
                for o in found.values_mut() { if *o == Owns::Unknown { *o = Owns::Yes } }
                let types: Vec<_> = h.params.iter().filter(|p| explicit(p.kind.mode)).map(|p| self.w.owns(def.0, &ast, p.kind.ty, &found, &mut vec![])).collect();
                let fun = (def, names.iter().map(|n| found[n]).collect());
                // One instruction of the machine, which copies what it needs into a register.
                let machine = name.starts_with("Lanes::") || self.w.describes(def.0);
                let mut does = if name.ends_with("Thing::ask") { vec![Does::Changes, Does::Reads] } else if machine { types.iter().map(|_| Does::Reads).collect() } else { self.w.does(&fun) };
                for (d, t) in does.iter_mut().zip(&types) { if *t == Owns::Proof { *d = Does::Nothing } }
                Some(Callee { def: Some(def), fun: Some(fun), fields: vec![], name, does, types })
            }
            Named::Theorem => Some(Callee { def: Some(def), fun: None, fields: vec![], name, does: vec![], types: vec![] }),
            Named::Type(id) | Named::Ctor(id, _) => {
                let ast = file.ast.clone();
                let tys: Vec<ExprId> = match (&ast[id].kind.item, self.w.named(def)?) {
                    (Item::Struct(_, _, fs), _) => fs.iter().map(|f| f.kind.value).collect(),
                    (Item::Inductive(_, _, cs), Named::Ctor(_, i)) => cs[i].kind.params.iter().filter(|p| explicit(p.kind.mode)).map(|p| p.kind.ty).collect(),
                    _ => return None,
                };
                let types: Vec<_> = tys.iter().map(|&t| self.w.owns(def.0, &ast, t, &HashMap::default(), &mut vec![])).collect();
                let span = self.ast[f].span;
                // A question to Linux is in the registers, and what a thing was asked is only in the meaning.
                let asks = matches!(&ast[id].kind.item, Item::Inductive(h, ..) if ast[h.name.kind] == "Request" && self.w.files[def.0].path.ends_with("std/world/thing.hthr"));
                let does = types.iter().map(|t| if asks { Does::Reads } else if *t == Owns::Proof { Does::Nothing } else { Does::Takes(span, What::Stored) }).collect();
                {
                    let fields = match &ast[id].kind.item { Item::Struct(_, _, fs) => fs.iter().map(|f| ast[f.kind.name.kind].to_owned()).collect(), _ => vec![] };
                    Some(Callee { def: None, fun: None, fields, name, does, types })
                }
            }
            // An operation of a class, or a field that is a function: only its type is known.
            Named::Field(id, i) => {
                let ast = file.ast.clone();
                let Item::Struct(_, _, fs) = &ast[id].kind.item else { return None };
                let (mut does, mut types, mut ty) = (vec![], vec![], fs[i].kind.value);
                loop {
                    match &ast[ty].kind {
                        Expr::Group(x) => ty = *x,
                        Expr::Binary(Binary::Arrow, a, b) => {
                            types.push(self.w.owns(def.0, &ast, *a, &HashMap::default(), &mut vec![]));
                            does.push(if lent(&ast, *a) { Does::Changes } else if *types.last().unwrap() == Owns::Proof { Does::Nothing } else { Does::Reads });
                            ty = *b
                        }
                        Expr::Call(..) if head_of(&ast, ty).is_some_and(|h| h.0 == "Pi") && let Some((_, [arg])) = head_of(&ast, ty) && let Expr::Lambda(ps, body) = &ast[arg.kind.value].kind => {
                            for p in ps.iter().filter(|p| explicit(p.kind.mode)) {
                                types.push(self.w.owns(def.0, &ast, p.kind.ty, &HashMap::default(), &mut vec![]));
                                does.push(if lent(&ast, p.kind.ty) { Does::Changes } else if *types.last().unwrap() == Owns::Proof { Does::Nothing } else { Does::Reads });
                            }
                            ty = *body
                        }
                        _ => break,
                    }
                }
                Some(Callee { def: Some(def), fun: None, fields: vec![], name, does, types })
            }
        }
    }

    /// `e` is a type, so `e.f(x)` is a function of it and `e` is no argument.
    fn is_type(&mut self, e: ExprId) -> bool {
        if let Expr::Path(p) = &self.ast[e].kind && self.ast[p.last().unwrap().kind].chars().next().is_some_and(char::is_uppercase) {
            return self.w.type_at(self.f, self.ast[e].span).is_none_or(|t| t.starts_with("Type") || t.starts_with("Sort") || t.contains("→ Type") || t.contains("-> Type"))
        }
        matches!(&self.ast[e].kind, Expr::Generic(..) | Expr::Binary(..))
    }

    /// Whether a function's first `n` arguments are proofs.
    fn of_proofs(&mut self, e: ExprId, n: usize) -> bool {
        let Some((ast, mut ty)) = self.w.type_at(self.f, self.ast[e].span).and_then(|t| World::type_tree(&t)) else { return false };
        let known = self.known.clone();
        for _ in 0..n {
            let (domain, rest) = match &ast[ty].kind {
                Expr::Binary(Binary::Arrow, a, b) => (*a, *b),
                Expr::Call(..) if let Some(("Pi", [arg])) = head_of(&ast, ty) && let Expr::Lambda(ps, body) = &ast[arg.kind.value].kind && ps.len() == 1 => (ps[0].kind.ty, *body),
                _ => return false,
            };
            if self.w.owns(self.f, &ast, domain, &known, &mut vec![]) != Owns::Proof { return false }
            ty = rest
        }
        true
    }

    /// A new value with these inside, each at the names that its place there has.
    fn put_together(&mut self, s: &mut State, whole: ExprId, parts: Vec<(Value, Vec<Vec<Part>>, Span)>) -> Value {
        let made = self.fresh(s, whole);
        let mut before: Vec<(Vec<Place>, Event)> = vec![];
        for (v, labels, span) in parts {
            if !self.alive(s, &v, Use::Kept) || v.places.is_empty() { continue }
            // One value can't be inside twice.
            let inside = s.all_inside(&v.places);
            if let Some((_, by)) = before.iter().find(|(b, _)| b.iter().any(|p| inside.iter().any(|q| p.meets(q).is_some()))) {
                let (by, name) = (by.clone(), self.called(s, &v));
                self.refuse(span, &name, &by, Use::Kept);
                continue
            }
            before.push((inside, Event { span, what: What::Stored, name: self.called(s, &v) }));
            for at in &made.places { for l in &labels { for p in &v.places {
                let mut at = at.clone();
                at.path.extend(l.iter().cloned());
                let hold = (at, p.clone());
                if !s.holds.contains(&hold) { s.holds.push(hold) }
            } } }
        }
        made
    }

    /// The function gets these, each as its code says.
    fn call(&mut self, s: &mut State, whole: ExprId, f: ExprId, args: &[Node<Arg>]) -> Value {
        let mut g = f;
        let mut angles: &[Node<Arg>] = &[];
        let ast = self.ast;
        while let Expr::Generic(h, ..) | Expr::Universes(h, _) | Expr::Group(h) = &ast[g].kind { if let Expr::Generic(_, a, _) = &ast[g].kind { angles = a } g = *h }
        let receiver = match &self.ast[g].kind { Expr::Project(r, _) if !self.is_type(*r) => Some(*r), _ => None };
        // A function that was handed in. What it does with its arguments isn't known: say that it reads them.
        if let Expr::Path(p) = &self.ast[g].kind && p.len() == 1 && self.local(s, self.ast[p[0].kind]).is_some() {
            for a in args { let v = self.eval(s, a.kind.value); self.read(s, &v) }
            return self.fresh(s, whole)
        }
        let given: Vec<_> = receiver.into_iter().chain(args.iter().filter(|a| a.kind.name.is_none()).map(|a| a.kind.value)).collect();
        let mut callee = self.callee(g, angles, &given);
        // `[x, y]`, `Succ(n)` and what else is built in.
        if callee.is_none() && let Expr::Path(p) = &ast[g].kind && let name = ast[p.last().unwrap().kind] && (name == "mk" || name.starts_with(char::is_uppercase)) {
            callee = Some(Callee { def: None, fun: None, fields: vec![], name: name.to_owned(), does: given.iter().map(|_| Does::Takes(ast[g].span, What::Stored)).collect(), types: vec![] })
        }
        let sign = matches!(&ast[g].kind, Expr::Path(p) if !ast[p[0].kind].starts_with(|c: char| c.is_alphabetic() || c == '_'));
        if callee.is_none() && !sign && matches!(&ast[g].kind, Expr::Path(_) | Expr::Project(..)) && !matches!(&ast[g].kind, Expr::Path(p) if ast[p[0].kind] == "_") { { let file = &self.w.files[self.f]; let line = file.text[..self.ast[f].span.start as usize].matches('\n').count() + 1; let what = format!("{} ({}:{line})", file.text[self.ast[f].span.start as usize..self.ast[f].span.end as usize].chars().take(50).collect::<String>(), file.path.file_name().unwrap().to_string_lossy()); *self.w.unresolved.entry(what).or_default() += 1; } }
        // Both are written out, and one of them is meant.
        if let [cond, yes, no] = args && callee.as_ref().is_some_and(|c| matches!(c.name.rsplit("::").next(), Some("choose" | "on_side"))) {
            let v = self.eval(s, cond.kind.value);
            self.read(s, &v);
            let mut t = s.clone();
            let a = self.eval(s, yes.kind.value);
            let b = self.eval(&mut t, no.kind.value);
            return self.meet(s, vec![(s.clone(), a), (t, b)], whole)
        }
        if let Some(c) = &callee && matches!(c.def.and_then(|d| self.w.named(d)), Some(Named::Theorem)) { return Value::default() }
        if receiver.is_none() && callee.is_none() && !matches!(&self.ast[g].kind, Expr::Path(_) | Expr::Project(..)) {
            let v = self.eval(s, g);
            self.read(s, &v)
        }
        let mut each: Vec<(Option<usize>, ExprId, Option<String>)> = vec![];
        if let Some(r) = receiver { each.push((Some(0), r, None)) }
        for a in args {
            let i = each.iter().filter(|x| x.0.is_some()).count();
            each.push((if a.kind.name.is_some() { None } else { Some(i) }, a.kind.value, a.kind.name.map(|n| self.ast[n.kind].to_owned())))
        }
        let mut values = vec![];
        for (nth, (i, e, named)) in each.into_iter().enumerate() {
            let mut does = match (&callee, i) {
                (Some(c), Some(i)) => c.does.get(i).cloned().unwrap_or(Does::Reads),
                // A field by its name.
                (Some(c), None) if c.def.is_none() => Does::Takes(self.ast[f].span, What::Stored),
                _ => Does::Reads,
            };
            if let (Some(c), Some(i)) = (&callee, i) && c.types.get(i) == Some(&Owns::Proof) { continue }
            let (e, marked) = match head_of(self.ast, e) { Some(("RefMut", [a])) => (a.kind.value, true), _ => (e, false) };
            if marked && does != Does::Sets { does = Does::Changes }
            // `set(s, 0, x)` without `&mut` leaves `s` as it was, and gives the new one back. In the machine that is `s`, changed.
            if !marked && !(nth == 0 && receiver.is_some()) {
                match does {
                    Does::Changes => does = Does::Takes(self.ast[f].span, What::Changed),
                    Does::Sets => does = Does::Gives(self.ast[f].span),
                    _ => {}
                }
            }
            if does == Does::Nothing || matches!(self.ast[e].kind, Expr::By(_)) { continue }
            let v = self.eval(s, e);
            values.push((v, does, self.ast[e].span, i.unwrap_or(usize::MAX), named));
        }
        // A constructor: the new value has them inside.
        if let Some(c) = &callee && c.def.is_none() {
            let labels: Vec<Vec<Part>> = values.iter().map(|x| { let short = c.name.rsplit("::").next().unwrap(); let mut l = vec![Part::Named(format!("{short}.{}", x.3))]; l.extend(c.fields.get(x.3).or(x.4.as_ref()).map(|f| Part::Named(f.clone()))); l }).collect();
            let parts = values.into_iter().zip(labels).map(|(x, l)| (x.0, l.into_iter().map(|p| vec![p]).collect(), x.2)).collect();
            return self.put_together(s, whole, parts)
        }
        // First what is read, and then what is given away or changed.
        let name = callee.as_ref().map_or_else(String::new, |c| c.name.clone());
        let how = if name == "List::len" { Use::Length } else { Use::Read };
        for (v, does, ..) in &values { if *does == Does::Reads { self.alive(s, v, how); } }
        for (v, does, span, at, _) in &values {
            match does {
                Does::Takes(_, what) => {
                    let what = if *what == What::Stored && callee.as_ref().is_some_and(|c| c.def.is_none()) { What::Stored } else { What::Taken(callee.as_ref().and_then(|c| c.fun.clone()).map(|f| (f, *at)), name.clone()) };
                    self.take(s, v, what, *span)
                }
                Does::Gives(_) if self.w.views => self.read(s, v),
                Does::Gives(_) => self.take(s, v, What::Taken(callee.as_ref().and_then(|c| c.fun.clone()).map(|f| (f, *at)), name.clone()), *span),
                Does::Changes => self.change(s, v, *span),
                Does::Sets => { self.alive(s, v, Use::Changed); }
                _ => {}
            }
        }
        // A view into what the arguments are now.
        if self.w.views {
            let given: Vec<_> = values.iter().filter(|x| matches!(x.1, Does::Gives(_))).flat_map(|x| s.all_inside(&x.0.places)).collect();
            if !given.is_empty() && !matches!(self.owns(whole), Owns::No | Owns::Proof) { return Value { places: given, under: None, span: Some(ast[whole].span) } }
        }
        self.fresh(s, whole)
    }

    // # Expressions

    fn eval(&mut self, s: &mut State, e: ExprId) -> Value {
        if s.over { return Value::default() }
        let span = self.ast[e].span;
        match &self.ast[e].kind {
            Expr::Group(x) => self.eval(s, *x),
            Expr::Path(p) if p.len() == 1 && let Some(i) = self.local(s, self.ast[p[0].kind]) => {
                let places = s.locals[i].places.clone();
                if places.is_empty() || matches!(self.w.type_at(self.f, span).map(|ty| self.w.owns_text(self.f, &ty, &self.known)), Some(Owns::No | Owns::Proof)) { return Value::default() }
                Value { places, under: Some((i, vec![])), span: Some(span) }
            }
            Expr::Project(x, n) => {
                if self.is_type(*x) { return self.fresh(s, e) }
                // A function without other arguments can be written like a field.
                let def = self.w.target(self.f, n.span.start);
                if let Some((d, _)) = &def && matches!(self.w.named(*d), Some(Named::Fn(_) | Named::Theorem)) { return self.call(s, e, e, &[]) }
                let v = self.eval(s, *x);
                let w = self.part(s, &v, Part::Named(self.ast[n.kind].to_owned()), span);
                match self.owns(e) {
                    Owns::Yes | Owns::Unknown => w,
                    Owns::Proof => Value::default(),
                    // A number is copied out.
                    Owns::No => { self.read(s, &w); Value::default() }
                }
            }
            Expr::Call(f, args) => {
                let borrows = head_of(self.ast, e).is_some_and(|h| h.0 == "RefMut");
                if !borrows && self.owns(e) == Owns::Proof { return Value::default() }
                match head_of(self.ast, e) {
                    Some(("Index", [xs, i])) => {
                        let i = self.eval(s, i.kind.value);
                        self.read(s, &i);
                        let v = self.eval(s, xs.kind.value);
                        let w = self.part(s, &v, Part::Any, span);
                        if matches!(self.owns(e), Owns::Yes) { return w }
                        self.read(s, &w);
                        return Value::default()
                    }
                    Some(("RefMut", [x])) => {
                        let v = self.eval(s, x.kind.value);
                        self.change(s, &v, span);
                        return v
                    }
                    _ => {}
                }
                self.call(s, e, *f, args)
            }
            Expr::Generic(f, ..) | Expr::Universes(f, _) => match &self.ast[*f].kind { Expr::Project(..) => self.eval(s, *f), _ => self.fresh(s, e) },
            Expr::Tuple(xs) => {
                let mut parts = vec![];
                for (i, &x) in xs.iter().enumerate() {
                    // `(a, b, c)` is `(a, (b, c))`.
                    let mut way = vec![Part::Named("snd".into()); i];
                    if i + 1 < xs.len() { way.push(Part::Named("fst".into())) }
                    parts.push((self.eval(s, x), vec![way], self.ast[x].span))
                }
                self.put_together(s, e, parts)
            }
            Expr::Format(parts, _) => { for (_, x) in parts { let v = self.eval(s, *x); self.read(s, &v) } self.fresh(s, e) }
            Expr::Unary(_, x) => { let v = self.eval(s, *x); self.read(s, &v); Value::default() }
            Expr::Binary(op, a, b) => {
                if matches!(op, Binary::Arrow | Binary::Iff | Binary::Disj | Binary::Conj) { return Value::default() }
                for x in [a, b] { let v = self.eval(s, *x); self.read(s, &v) }
                // A condition is a bit. Sums can be of lists too.
                if matches!(op, Binary::Or | Binary::And | Binary::Eq | Binary::Ne | Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge | Binary::Divides) { return Value::default() }
                self.fresh(s, e)
            }
            // Code that runs later, maybe more than once.
            Expr::Lambda(ps, body) => {
                if matches!(self.owns(e), Owns::Proof) { return Value::default() }
                // `λ h => x`, where `h` is a proof, is `x`.
                if self.of_proofs(e, ps.len()) { return self.eval(s, *body) }
                let mut t = s.clone();
                self.rounds(&mut t, |me, t| {
                    for p in ps {
                        let owned = me.owned_name(p.kind.name.span);
                        let v = me.fresh_if(t, owned, p.kind.name.span);
                        me.bind(t, me.ast[p.kind.name.kind], &v)
                    }
                    let v = me.eval(t, *body);
                    me.take(t, &v, What::Returned, me.ast[*body].span)
                });
                *s = t;
                Value::default()
            }
            Expr::Try(x) => {
                let v = self.eval(s, *x);
                self.ways_out.push(s.clone());
                let w = self.part(s, &v, Part::Named("Ok.0".into()), span);
                if self.owns(e) == Owns::Yes { w } else { self.read(s, &w); Value::default() }
            }
            Expr::If { cond, capture: _, yes, no } => {
                let v = self.eval(s, *cond);
                self.read(s, &v);
                let depth = s.locals.len();
                let mut t = s.clone();
                let mut a = self.eval(s, *yes);
                let mut b = self.eval(&mut t, *no);
                self.leave(s, depth, &mut a);
                self.leave(&mut t, depth, &mut b);
                self.meet(s, vec![(s.clone(), a), (t, b)], e)
            }
            Expr::Match(x, _, _, arms) => {
                // `match (a, b)` looks at two values, and makes no pair.
                let parts = match &self.ast[*x].kind { Expr::Tuple(xs) => Some(xs.clone()), _ => None };
                let values: Vec<_> = match &parts { Some(xs) => xs.iter().map(|&x| self.eval(s, x)).collect(), None => vec![self.eval(s, *x)] };
                for v in &values { self.read(s, v) }
                let depth = s.locals.len();
                let mut ends = vec![];
                for arm in arms {
                    let mut t = s.clone();
                    match (&parts, &self.ast[arm.kind.pat].kind) {
                        (Some(_), Pattern::Tuple(ps)) if ps.len() == values.len() => for (&p, v) in ps.iter().zip(&values) { self.pattern(&mut t, p, v) },
                        (Some(_), _) => {}
                        (None, _) => self.pattern(&mut t, arm.kind.pat, &values[0]),
                    }
                    // What the recursion made.
                    for &p in arm.kind.ih.iter().flatten() {
                        let v = self.fresh_if(&mut t, true, self.ast[p].span);
                        self.pattern(&mut t, p, &v)
                    }
                    let mut v = self.eval(&mut t, arm.kind.body);
                    self.leave(&mut t, depth, &mut v);
                    ends.push((t, v))
                }
                self.meet(s, ends, e)
            }
            Expr::Block(stmts, last) => {
                let depth = s.locals.len();
                for &x in stmts { if !s.over { self.statement(s, x) } }
                let mut v = match last { Some(x) => self.eval(s, *x), None => Value::default() };
                self.leave(s, depth, &mut v);
                v
            }
            Expr::Corec { init, .. } => { let v = self.eval(s, *init); self.take(s, &v, What::Stored, span); self.fresh(s, e) }
            Expr::By(_) | Expr::Hole(_) | Expr::Nat(_) | Expr::Sort(_) | Expr::InferredSort | Expr::Ranged(_) | Expr::Within(_) | Expr::Known(_) => Value::default(),
            Expr::Str(_) | Expr::Path(_) => self.fresh(s, e),
        }
    }

    /// The variables from `depth` on are gone. A value can still lie under one of them, and is looked at now.
    fn leave(&mut self, s: &mut State, depth: usize, v: &mut Value) {
        if v.under.as_ref().is_some_and(|u| u.0 >= depth) { if !s.over { self.read(s, v) } v.under = None }
        s.locals.truncate(depth);
    }

    /// The ways through an `if` or a `match` come together.
    fn meet(&mut self, s: &mut State, ends: Vec<(State, Value)>, e: ExprId) -> Value {
        let mut out: Option<State> = None;
        let mut value = Value { places: vec![], under: None, span: Some(self.ast[e].span) };
        for (mut t, v) in ends {
            if t.over { if out.is_none() { out = Some(t) } continue }
            // Which name it lies under may differ from way to way.
            self.read(&mut t, &v);
            for p in v.places { if !value.places.contains(&p) { value.places.push(p) } }
            out = Some(match out { None => t, Some(o) => Self::join(o, t) });
        }
        *s = out.unwrap_or_else(|| State { over: true, ..s.clone() });
        value
    }

    fn statement(&mut self, s: &mut State, id: heather_syntax_v2::StmtId) {
        let span = self.ast[id].span;
        match &self.ast[id].kind {
            Stmt::Bind { binding: Binding::Have, .. } => {}
            Stmt::Bind { name, value, .. } => {
                if self.owns(*value) == Owns::Proof { return self.bind(s, self.ast[name.kind], &Value::default()) }
                let v = self.eval(s, *value);
                self.read(s, &v);
                self.bind(s, self.ast[name.kind], &v)
            }
            Stmt::Assign(place, value) => {
                let v = self.eval(s, *value);
                match &self.ast[*place].kind {
                    Expr::Path(p) if p.len() == 1 && let Some(i) = self.local(s, self.ast[p[0].kind]) => {
                        self.read(s, &v);
                        // What was lent gets the new value: it is written into the owner's memory.
                        if s.locals[i].lent {
                            let own: Vec<_> = s.locals[i].places.clone();
                            if v.places.iter().any(|p| !own.contains(p)) {
                                self.take(s, &v, What::Stored, span);
                                let by = Event { span, what: What::Changed, name: s.locals[i].name.clone() };
                                self.replace(s, &own, Some(i), &by)
                            }
                            s.locals[i].spoiled.clear();
                            return
                        }
                        (s.locals[i].places, s.locals[i].spoiled) = (v.places, vec![])
                    }
                    _ => {
                        self.take(s, &v, What::Stored, self.ast[*value].span);
                        let mut to = match head_of(self.ast, *place) {
                            Some(("Index", [xs, i])) => { let i = self.eval(s, i.kind.value); self.read(s, &i); let w = self.eval(s, xs.kind.value); self.part(s, &w, Part::Any, span) }
                            _ => match &self.ast[*place].kind {
                                Expr::Project(x, n) => { let w = self.eval(s, *x); self.part(s, &w, Part::Named(self.ast[n.kind].to_owned()), span) }
                                _ => self.eval(s, *place),
                            },
                        };
                        // A number beside a list is in a register.
                        if v.places.is_empty() && self.owns(*value) != Owns::Yes && to.places.iter().all(|p| !p.path.contains(&Part::Any)) && !matches!(head_of(self.ast, *place), Some(("Index", _))) {
                            self.alive(s, &to, Use::Changed);
                            return
                        }
                        // The new value makes this part whole again.
                        if let Some((i, path)) = &to.under { let path = path.clone(); s.locals[*i].spoiled.retain(|(p, _)| p.contains(&Part::Any) || !p.starts_with(&path)) }
                        to.span = Some(self.ast[*place].span);
                        if self.alive(s, &to, Use::Changed) && !to.places.is_empty() {
                            let by = Event { span, what: What::Changed, name: self.called(s, &to) };
                            self.replace(s, &to.places, to.under.as_ref().map(|u| u.0), &by)
                        }
                    }
                }
            }
            Stmt::Return(x) => {
                if let Some(x) = x { let v = self.eval(s, *x); self.take(s, &v, What::Returned, self.ast[*x].span) }
                self.ways_out.push(s.clone());
                s.over = true
            }
            // The answer of `f(x)?;` is nothing.
            Stmt::Eval(x) if let Expr::Try(y) = &self.ast[*x].kind => { let v = self.eval(s, *y); self.ways_out.push(s.clone()); self.read(s, &v) }
            Stmt::Eval(x) => { let v = self.eval(s, *x); self.read(s, &v) }
            Stmt::While(cond, body) => self.rounds(s, |me, t| {
                let v = me.eval(t, *cond);
                me.read(t, &v);
                me.eval(t, *body);
            }),
            Stmt::For { iter, capture, body } => {
                // `&mut input` is asked for a piece in each round. Everything else is read.
                let lends = head_of(self.ast, *iter).is_some_and(|h| h.0 == "RefMut");
                let v = self.eval(s, *iter);
                self.read(s, &v);
                let owned = self.owned_name(capture.span);
                self.rounds(s, |me, t| {
                    if lends { me.eval(t, *iter); } else { me.read(t, &v) }
                    let w = if !owned { Value::default() } else if lends || v.places.is_empty() { me.fresh_if(t, true, capture.span) } else { me.part(t, &v, Part::Any, capture.span) };
                    me.bind(t, me.ast[capture.kind], &w);
                    me.eval(t, *body);
                })
            }
        }
    }
}

// # What it says

fn functions(ast: &Ast<'_>, ids: &[DeclId], out: &mut Vec<u32>) {
    for &id in ids {
        match &ast[id].kind.item {
            Item::Namespace(_, inside) | Item::Mutual(inside) => functions(ast, inside, out),
            Item::Fn(h, result, body) if !makes_types(ast, *result) && !matches!(ast[*body].kind, Expr::By(_)) && !ast.syntax.iter().any(|x| matches!(x, Surface::Generate(d) if *d == id)) => out.push(h.name.span.start),
            _ => {}
        }
    }
}

/// Whether it is changed in the end, by a function that is called or by one that this one calls.
fn changes(w: &World, what: &What, depth: usize) -> bool {
    match what {
        What::Changed => true,
        What::Taken(Some((fun, i)), _) if depth < 20 => match w.does.get(fun).and_then(|d| d.get(*i)) {
            Some(Does::Changes) => true,
            Some(Does::Takes(_, what)) => changes(w, what, depth + 1),
            _ => false,
        },
        _ => false,
    }
}

fn say(w: &World, by: &Event) -> String {
    let under = if by.name.is_empty() { String::new() } else { format!(" under the name `{}`", by.name) };
    match &by.what {
        What::Changed => format!("changed here{under}"),
        What::Taken(_, f) if f.is_empty() => format!("given away here{under}"),
        What::Taken(def, f) => {
            let short = f.rsplit("::").next().unwrap();
            // Why this function takes it.
            let why = def.as_ref().and_then(|(d, i)| match w.does.get(d)?.get(*i)? { Does::Takes(_, what) => Some(what), Does::Gives(_) => Some(&What::Returned), _ => None }).map_or("", |what| match what {
                What::Changed => ", which changes it",
                What::Returned => ", which returns it or a part of it",
                What::Stored => ", which stores it",
                What::Taken(..) => ", which hands it on",
            });
            format!("`{short}` takes it here{under}{why}")
        }
        What::Stored => format!("stored here{under}"),
        What::Returned => format!("returned here{under}"),
    }
}

/// Look at the functions until nothing changes. What a function takes can depend on what another one takes, and it only ever
/// goes from reading to taking.
fn settle(w: &mut World, all: &[Def]) -> Vec<Refusal> {
    for &def in all { w.does(&(def, vec![])); }
    loop {
        w.changed = false;
        w.refusals.clear();
        w.blind.clear();
        w.unresolved.clear();
        for fun in w.does.keys().cloned().collect::<Vec<_>>() { w.look(&fun) }
        if !w.changed { return w.refusals.clone() }
    }
}

pub fn run(args: &Args) -> Result<(), String> {
    let mut w = World { cache: args.get("--cache").ok_or("missing --cache DIR")?.into(), ..Default::default() };
    let mut all = vec![];
    for file in args.files()? {
        let path = Path::new(&file).canonicalize().map_err(|e| format!("{file}: {e}"))?;
        let f = w.file(&path)?;
        if let Err(e) = w.session(f) { eprintln!("{e}"); continue }
        let mut found = vec![];
        functions(&w.files[f].ast, &w.files[f].ast.roots, &mut found);
        all.extend(found.into_iter().map(|at| (f, at)));
    }
    let strict = settle(&mut w, &all);
    w.views = true;
    w.does.clear();
    settle(&mut w, &all);
    let mut own: Vec<_> = w.refusals.iter().filter(|r| all.contains(&r.def)).cloned().collect();
    own.sort_by_key(|r| (r.file, r.used.start));
    let mut counts = [0; 5];
    for r in &own {
        let file = &w.files[r.file];
        let changed = changes(&w, &r.by.what, 0);
        let kind = match (changed, r.how) { (_, Use::Length) => 0, (true, Use::Read) => 1, (true, _) => 2, (false, Use::Read) => 3, (false, _) => 4 };
        counts[kind] += 1;
        let used = match r.how { Use::Length => "asked for its length", Use::Read => "read", Use::Kept => "kept", Use::Changed => "changed" };
        println!("{}", diagnostic(&file.path.display().to_string(), file.text, r.used, &format!("`{}` is {used}, and before that {} (in `{}`)", r.name, if changed { "its memory was changed" } else { "it was given away" }, r.function)));
        println!("  {}", diagnostic(&file.path.display().to_string(), file.text, r.by.span, &say(&w, &r.by)));
    }
    let bad: BTreeSet<_> = own.iter().map(|r| r.def).collect();
    println!("{} functions, {} of them refused, at {} places:", all.len(), bad.len(), own.len());
    println!("  {} only ask for the length of something that is gone.", counts[0]);
    println!("  {} read an old value after a change. The compiler reads it before the change.", counts[1]);
    println!("  {} keep or change the old value too. The compiler makes a second block.", counts[2]);
    println!("  {} read something that was given away, and nobody has changed it.", counts[3]);
    println!("  {} would give it a second owner.", counts[4]);
    let more: Vec<_> = strict.iter().filter(|r| all.contains(&r.def) && !own.iter().any(|o| o.file == r.file && o.used == r.used)).collect();
    println!("Without views {} more places are refused, in {} functions.", more.len(), more.iter().map(|r| r.def).collect::<BTreeSet<_>>().len());
    for r in &more {
        let file = &w.files[r.file];
        println!("{}", diagnostic(&file.path.display().to_string(), file.text, r.used, &format!("without views: `{}` in `{}`", r.name, r.function)));
        println!("  {}", diagnostic(&file.path.display().to_string(), file.text, r.by.span, &say(&w, &r.by)));
    }
    let library = w.refusals.iter().filter(|r| !all.contains(&r.def)).map(|r| r.def).collect::<BTreeSet<_>>();
    println!("Behind them {} functions of other files, {} of them refused.", w.does.keys().map(|k| k.0).filter(|d| !all.contains(d)).collect::<BTreeSet<_>>().len(), library.len());
    if args.has("--library") {
        for r in w.refusals.iter().filter(|r| !all.contains(&r.def)) {
            let file = &w.files[r.file];
            println!("{}", diagnostic(&file.path.display().to_string(), file.text, r.used, &format!("`{}` in `{}` {:?}", r.name, r.function, r.fun.1)));
            println!("  {}", diagnostic(&file.path.display().to_string(), file.text, r.by.span, &say(&w, &r.by)));
        }
    }
    if args.has("--library") {
        for ((def, types), does) in &w.does {
            let file = &w.files[def.0];
            let rest = &file.text[def.1 as usize..];
            println!("  {} {types:?}: {}", rest.split(['(', '<', ' ']).next().unwrap(), does.iter().map(|d| match d { Does::Nothing => "a proof", Does::Reads => "reads", Does::Gives(_) => "gives a part", Does::Takes(..) => "takes", Does::Sets => "sets numbers", Does::Changes => "changes" }).collect::<Vec<_>>().join(", "));
        }
    }
    if !w.unresolved.is_empty() {
        println!("Calls of something that it can't find, taken as reading: {}", w.unresolved.iter().map(|(t, n)| format!("{t} ({n})")).collect::<Vec<_>>().join(", "));
    }
    if !w.blind.is_empty() {
        println!("Places without a type, taken as numbers: {}", w.blind.iter().map(|(t, n)| format!("{t} ({n})")).collect::<Vec<_>>().join(", "));
    }
    if !w.unknown.is_empty() {
        println!("Types that it doesn't know, and takes for numbers: {}", w.unknown.iter().map(|(t, n)| format!("{t} ({n})")).collect::<Vec<_>>().join(", "));
    }
    Ok(())
}
