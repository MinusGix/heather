//! Which functions become routines of their own.
//!
//! A function that another one calls is written into it. That is the fastest, but the kernel runs the
//! compiler for the proof about each routine, and may take so many steps and no more. So if a function is
//! too much for one proof, the largest one that it calls outside of all loops becomes a routine. A
//! function that calls itself always does, since it can't be written into anything.
//!
//! What is chosen here goes into a module, with the two lines for each that somebody could have
//! written: `fn f::native → Native(f) { by read }` and `register native f::native`. So nothing here has to
//! be right: a bad choice makes slow code, or none.
use super::*;
use heather_syntax_v2::{Expr, Span, Stmt};

/// The module with the native code of what was chosen.
pub(super) const MODULE: &str = "chosen_routines";

/// Why a function has no code.
#[derive(Clone)]
pub(super) enum Stuck {
    /// The proof about the code of this one takes too many steps.
    TooLarge(String),
    /// This function calls itself, and one in this file calls it.
    CallsItself(String, String),
}

/// A function with a routine of its own, and why.
#[derive(Clone)]
pub(super) struct Chosen { pub path: String, pub why: String }

/// The import line for the module, and the module itself for a proof that has to stand alone.
pub(super) fn import() -> String { format!("import {MODULE};\n") }

pub(super) fn declarations(chosen: &[Chosen]) -> String {
    chosen.iter().map(|Chosen { path: f, .. }| format!("fn {f}::native → Native({f}) {{ by read }}\n\nregister native {f}::native;\n\n")).collect()
}

/// Try, and where a function has no code choose one more routine, until there is code or nothing to choose.
pub(super) fn choosing<T>(questions: impl Fn(&[Chosen]) -> Result<Questions, String>, attempt: impl Fn(&Questions) -> Result<T, String>) -> Result<T, String> {
    let (mut chosen, mut useless, mut newest): (Vec<Chosen>, Vec<String>, Option<String>) = Default::default();
    let mut last: Option<(String, Stuck)> = None;
    loop {
        let q = questions(&chosen)?;
        let why = match attempt(&q) { Ok(made) => return Ok(made), Err(why) => why };
        match (q.stuck.take(), newest.take()) {
            (Some(stuck), _) => last = Some((why.clone(), stuck)),
            // The reader can't make code for the newest one by itself, for example since it takes a `Nat`.
            (None, Some(bad)) if !q.opened.get() => { chosen.retain(|f| f.path != bad); useless.push(bad) }
            _ => return Err(why),
        }
        let Some((why, stuck)) = &last else { return Err(why) };
        let all = Functions::of(&q);
        let own: Vec<_> = chosen.iter().map(|c| c.path.clone()).collect();
        let Some(next) = all.choices(stuck, &own).into_iter().find(|f| !useless.contains(f)) else { return Err(why.clone()) };
        let why = match stuck {
            Stuck::CallsItself(..) => "it calls itself".into(),
            Stuck::TooLarge(whole) => format!("`{}` with it would be too much for one proof", short(whole)),
        };
        chosen.push(Chosen { path: next.clone(), why });
        let order = all.in_order(&chosen.iter().map(|c| c.path.clone()).collect::<Vec<_>>());
        chosen.sort_by_key(|c| order.iter().position(|path| *path == c.path));
        newest = Some(next);
    }
}

/// A function of the program, with the size of its source and what it calls.
struct Function { path: String, file: String, size: usize, calls: Vec<Call> }

/// A call as it is written, such as `Pages::take`, and in how many loops it is.
struct Call { name: String, loops: usize }

/// The functions of the program, and the names of those that have native code of their own already.
pub(super) struct Functions(Vec<Function>, Vec<usize>);

impl Functions {
    /// Those of a program: of its files, and of the library's that the compiler isn't made of.
    fn of(q: &Questions) -> Self {
        let mut compiler: HashSet<&str> = HashSet::default();
        let mut open: Vec<&str> = q.compiler.iter().map(String::as_str).collect();
        while let Some(name) = open.pop() {
            if !compiler.insert(name) { continue }
            if let Some(file) = q.files.iter().find(|f| f.name == name) { open.extend(file.imports.iter().map(String::as_str)) }
        }
        let (mut all, mut registered) = (Vec::new(), Vec::new());
        for file in q.files.iter().filter(|f| !compiler.contains(f.name.as_str()) && f.name != QUESTIONS && f.name != MODULE) {
            let ast = parse_file(&file.text);
            functions(&ast, &ast.roots, "", &mut |id, name| all.push(Function::of(&ast, id, file.name.clone(), &name)));
            registered.extend(ast.decls.iter().filter_map(|d| match &d.kind.item {
                Item::Register(_, path) => path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::").strip_suffix("::native").map(|name| (file.name.clone(), name.to_owned())),
                _ => None,
            }));
        }
        let mut all = Self(all, vec![]);
        all.1 = registered.iter().filter_map(|(file, name)| all.called(name, file)).collect();
        all
    }

    /// The one function that a name can mean in a file. Those of the same file come first.
    fn called(&self, name: &str, file: &str) -> Option<usize> {
        let named: Vec<usize> = (0..self.0.len()).filter(|&i| self.0[i].path.strip_suffix(name).is_some_and(|rest| rest.ends_with("::"))).collect();
        let here: Vec<usize> = named.iter().copied().filter(|&i| self.0[i].file == file).collect();
        match (&here[..], &named[..]) { ([one], _) | ([], [one]) => Some(*one), _ => None }
    }

    fn at(&self, path: &str) -> Option<usize> { self.0.iter().position(|f| f.path == path) }

    /// What `from` calls and what that calls, but for what the routines `own` call. With the number of
    /// loops around the call, where it has the most.
    fn reached(&self, from: usize, own: &[String]) -> Vec<(usize, usize)> {
        let mut found: Vec<(usize, usize)> = Vec::new();
        let mut open = vec![(from, 0)];
        while let Some((at, around)) = open.pop() {
            for call in &self.0[at].calls {
                let Some(to) = self.called(&call.name, &self.0[at].file) else { continue };
                let loops = around + call.loops;
                if to == from || self.1.contains(&to) || own.contains(&self.0[to].path) { continue }
                match found.iter_mut().find(|f| f.0 == to) {
                    Some(f) if f.1 >= loops => continue,
                    // A function that calls itself in a loop would go on for ever.
                    Some(_) if loops > 8 => continue,
                    Some(f) => f.1 = loops,
                    None => found.push((to, loops)),
                }
                open.push((to, loops));
            }
        }
        found
    }

    /// With all that it calls.
    fn whole_size(&self, at: usize, own: &[String]) -> usize { self.0[at].size + self.reached(at, own).iter().map(|f| self.0[f.0].size).sum::<usize>() }

    /// What could become a routine, the best first: what is in the fewest loops, since a call costs
    /// something, and then the largest.
    fn choices(&self, stuck: &Stuck, own: &[String]) -> Vec<String> {
        let found = match stuck {
            Stuck::CallsItself(name, file) => self.called(name, file).into_iter().filter(|f| !self.1.contains(f)).collect(),
            Stuck::TooLarge(from) => {
                let Some(from) = self.at(from) else { return vec![] };
                let mut all = self.reached(from, own);
                all.sort_by_key(|&(at, loops)| (loops, std::cmp::Reverse(self.whole_size(at, own))));
                all.into_iter().map(|f| f.0).collect::<Vec<_>>()
            }
        };
        found.into_iter().map(|f| self.0[f].path.clone()).filter(|path| !own.contains(path)).collect()
    }

    /// What another one calls comes first, as its code has to be there by then.
    fn in_order(&self, own: &[String]) -> Vec<String> {
        let mut out = Vec::new();
        fn add(all: &Functions, own: &[String], path: &String, out: &mut Vec<String>, depth: usize) {
            if out.contains(path) || depth > own.len() { return }
            if let Some(at) = all.at(path) {
                for f in all.reached(at, &[]) { let next = &all.0[f.0].path; if own.contains(next) && next != path { add(all, own, next, out, depth + 1) } }
            }
            if !out.contains(path) { out.push(path.clone()) }
        }
        for path in own { add(self, own, path, &mut out, 0) }
        out
    }
}

impl Function {
    fn of(ast: &Ast<'_>, id: DeclId, file: String, name: &str) -> Self {
        let whole = ast[id].span;
        let inside = |s: Span, of: Span| of.start <= s.start && s.end <= of.end;
        let rounds: Vec<Span> = ast.stmts.iter().filter(|s| inside(s.span, whole)).filter_map(|s| match s.kind { Stmt::While(..) | Stmt::For { .. } => Some(s.span), _ => None }).collect();
        let mut calls = Vec::new();
        let mut size = 0;
        for e in ast.exprs.iter().filter(|e| inside(e.span, whole)) {
            size += 1;
            let name = match &e.kind {
                Expr::Path(p) => p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"),
                Expr::Project(_, n) => ast[n.kind].to_owned(),
                _ => continue,
            };
            calls.push(Call { name, loops: rounds.iter().filter(|r| inside(e.span, **r)).count() });
        }
        Self { path: format!("{file}::{name}"), file, size, calls }
    }
}

/// Every `fn` of a file with its name there.
fn functions(ast: &Ast<'_>, ids: &[DeclId], scope: &str, found: &mut dyn FnMut(DeclId, String)) {
    for &id in ids {
        match &ast[id].kind.item {
            Item::Namespace(n, inner) => functions(ast, inner, &format!("{scope}{}::", ast[n.kind]), found),
            Item::Mutual(inner) => functions(ast, inner, scope, found),
            Item::Fn(h, ..) => {
                let qualifier: String = heather_elab_v2_arena::Module::qualifier(ast, id).iter().map(|n| format!("{}::", ast[n.kind])).collect();
                found(id, format!("{scope}{qualifier}{}", ast[h.name.kind]))
            }
            _ => {}
        }
    }
}
