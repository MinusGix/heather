//! Which functions become routines of their own.
//!
//! A function that another one calls is written into it. That is the fastest, but the kernel runs the
//! compiler for the proof about each routine, may take so many steps and no more, and takes its time.
//! So there are three reasons for a routine:
//!
//! - A function calls itself. It can't be written into anything.
//! - A function is too much for one proof, or to read. Then the largest one that it calls becomes a routine, outside of
//!   loops if there is one. The start of a program calls `main`, and then that is the first to try.
//! - A function takes more than nine tenths of what one proof may take, and with another one cut out the largest
//!   proof takes at most two thirds. What helps less isn't cut out, since code without the call is faster.
//!   And what is called in a loop is only cut out if it has a loop itself, so that a call is little beside
//!   it. Without that, `utf8_valid` in the race takes five times as long, with a call for each byte.
//!
//! What is chosen here goes into a module, with the two lines for each that somebody could have
//! written: `fn f::native → Native(f) { by read }` and `register native f::native`. A generic function gets
//! them for the types that the program calls it with: `Native(twice<Output>)`. And one that takes a function gets a function of
//! its own for each that it is called with, `each_file(program, copy_file, …)`, and an equation. So nothing here has to
//! be right: a bad choice makes slow code, or none. That's also why the next build may simply take what
//! the last one has found out.
use super::*;
use heather_syntax_v2::{Expr, Span, Stmt};
use std::{cmp::Reverse, collections::{BTreeMap, BTreeSet}, hash::{DefaultHasher, Hash, Hasher}};

/// The module with the native code of what was chosen.
pub(super) const MODULE: &str = "chosen_routines";

/// From here on a proof is so much that a smaller one is looked for.
const MUCH: u64 = STEPS / 10 * 9;
/// How many functions are tried for that. Each one costs as much as a build.
const TRIED: usize = 2;

/// Why another choice could be better.
#[derive(Clone)]
pub(super) enum Stuck {
    /// The proof about the code of this one takes too many steps, or reading it does.
    TooLarge(String),
    /// It takes this many, which is much.
    Much(String, u64),
    /// What is being tried doesn't make the proof much smaller.
    NoHelp,
    /// This function calls itself, and one in this file calls it.
    CallsItself(String, String),
}

/// A function with a routine of its own, and why.
#[derive(Clone)]
pub(super) struct Chosen { pub path: String, pub why: String, called: bool }

/// The function, without the types that it is given: `twice` of `twice<Output>`.
fn function(path: &str) -> &str { path.split_once(['<', '|']).map_or(path, |(f, _)| f) }

/// A call with a function among the arguments: the function that is called with its types, the parameters that are left, the
/// result, and the arguments (`Module::with_functions` in the elaborator).
fn call_with(path: &str) -> Option<[&str; 4]> { path.split('|').collect::<Vec<_>>().try_into().ok() }

/// The same without the modules: `twice<Output>` of `cat::twice<std::world::output::Output>`.
pub(super) fn shown(path: &str) -> String {
    path.split('|').next().unwrap().split_inclusive(|c: char| !c.is_alphanumeric() && !"_:".contains(c)).map(short).collect()
}

/// The same with the module of the function, as a debugger shows it.
pub(super) fn symbol(path: &str) -> String { format!("{}{}", function(path), shown(&path[function(path).len()..])) }

/// How the code of each is called, in front of `::native`.
pub(super) fn names(chosen: &[Chosen]) -> Vec<String> {
    chosen.iter().enumerate().map(|(i, c)| {
        let f = function(&c.path);
        if f == c.path { return f.to_owned() }
        format!("{f}::for_{}", chosen[..=i].iter().filter(|c| function(&c.path) == f).count())
    }).collect()
}

/// What a build knows of its routines.
#[derive(Clone, Default)]
pub(super) struct Choice {
    pub chosen: Vec<Chosen>,
    /// What can't be a routine, or doesn't help.
    useless: Vec<String>,
    /// The newest one, and if it's only there for a smaller proof, the function that this is about with its steps.
    newest: Option<String>,
    trial: Option<(String, u64)>,
    /// The last build has found that nothing is better.
    settled: bool,
}

/// The import line for the module, and the module itself for a proof that has to stand alone.
pub(super) fn import() -> String { format!("import {MODULE};\n") }

pub(super) fn declarations(chosen: &[Chosen]) -> String {
    chosen.iter().zip(names(chosen)).map(|(Chosen { path, called, .. }, name)| if let Some([call, params, result, args]) = call_with(path) {
        format!("fn {name}({params}) → {result} {{ {call}({args}) }}\n\ntheorem {name}_is({params}): {call}({args}) = {name}({}) {{ Refl() }}\n\nfn {name}::native → Native({name}) {{ by read }}\n\nregister native {name}::native;\n\nregister native {name}_is;\n\n", arguments(params))
    } else {
        format!("fn {name}::native → Native({path}{}) {{ by read }}\n\nregister native {name}::native;\n\n", if *called { "()" } else { "" })
    }).collect()
}

/// The names of these parameters. A type has commas only between brackets.
fn arguments(params: &str) -> String {
    let (mut deep, mut names, mut at) = (0i32, vec![], 0);
    for (i, c) in params.char_indices().chain([(params.len(), ',')]) {
        match c {
            '<' | '(' => deep += 1,
            '>' | ')' => deep -= 1,
            ',' if deep == 0 => { names.extend(params[at..i].split_once(':').map(|(name, _)| name.trim())); at = i + 1; }
            _ => {}
        }
    }
    names.join(", ")
}

/// The function that a routine is about, if this is one that [declarations] has written for it.
pub(super) fn written_for<'a>(of: &'a str, chosen: &'a [Chosen]) -> &'a str {
    let Some(name) = of.strip_prefix(MODULE).and_then(|rest| rest.strip_prefix("::")) else { return of };
    chosen.iter().zip(names(chosen)).find(|(_, n)| n == name).map_or(of, |(c, _)| &c.path)
}

/// Try, and choose other routines as long as something says that this could be better. `memory` is for what
/// was found out.
pub(super) fn choosing<T>(memory: &Path, questions: impl Fn(&Choice) -> Result<Questions, String>, attempt: impl Fn(&Questions) -> Result<T, String>) -> Result<T, String> {
    let mut q = questions(&Choice::default())?;
    let memory = Memory::of(memory, &q);
    let mut choice = memory.read().unwrap_or_default();
    if !choice.chosen.is_empty() { q = questions(&choice)? }
    q.choice.settled = choice.settled;
    let mut last: Option<(String, Stuck)> = None;
    // An attempt that ends early doesn't find out all types.
    let mut given = BTreeSet::new();
    loop {
        let why = match attempt(&q) {
            Ok(made) => {
                if last.is_some() { memory.write(&choice) }
                return Ok(made)
            }
            Err(why) => why,
        };
        given.append(&mut q.given.borrow_mut());
        let (stuck, newest, trial) = (q.stuck.take(), choice.newest.take(), choice.trial.take());
        match (stuck, newest) {
            // It isn't as it was.
            _ if choice.settled => choice = Choice::default(),
            // The reader can't make code for the newest one by itself, for example since it takes a `Nat`.
            (None, Some(bad)) if !q.opened.get() => choice.refuse(bad),
            (Some(Stuck::NoHelp), Some(bad)) => choice.refuse(bad),
            (Some(Stuck::TooLarge(_)), Some(bad)) if trial.is_some() => choice.refuse(bad),
            (Some(stuck), _) => last = Some((why, stuck)),
            _ => return Err(why),
        }
        if let Some((why, stuck)) = &last {
            *q.given.borrow_mut() = given.clone();
            match Functions::of(&q).next(stuck, &choice) {
                Some(next) => choice = next,
                // Then it stays as much as it is.
                None if matches!(stuck, Stuck::Much(..)) => {}
                None => return Err(why.clone()),
            }
        }
        q = questions(&choice)?;
    }
}

impl Choice {
    fn refuse(&mut self, bad: String) {
        self.chosen.retain(|f| f.path != bad);
        self.useless.push(bad)
    }
}

impl Questions {
    /// How many steps the kernel may take for this one. A trial that needs more doesn't help.
    pub fn most(&self, path: &str) -> u64 {
        match &self.choice.trial {
            Some((whole, before)) if path == whole || self.choice.newest.as_deref() == Some(path) => before * 2 / 3,
            _ => STEPS,
        }
    }

    /// Whether another choice could be better, now that the kernel has compiled this one. In a program with a
    /// memory a try takes much longer than a smaller proof could save.
    pub fn better(&self, path: &str, steps: u64) -> Option<Stuck> {
        if self.choice.settled || steps <= MUCH || self.has_memory.get() { return None }
        let much = Stuck::Much(path.to_owned(), steps);
        Functions::of(self).next(&much, &self.choice).is_some().then_some(much)
    }
}

/// What the last build of the same functions has found out, in one file for each program.
struct Memory { file: PathBuf, key: String }

impl Memory {
    fn of(dir: &Path, q: &Questions) -> Self {
        let hash = |of: &dyn Fn(&mut DefaultHasher)| { let mut h = DefaultHasher::new(); of(&mut h); format!("{:016x}", h.finish()) };
        let file = hash(&|h| (&q.exports, q.files.iter().find(|f| f.name == q.modules[0]).map(|f| &f.path)).hash(h));
        let all = Functions::of(q);
        let key = hash(&|h| {
            q.rules.hash(h);
            for file in Functions::compiler(q) { file.text.hash(h) }
            for from in q.exports.iter().filter_map(|path| all.at(path)) {
                for at in std::iter::once(from).chain(all.reached(from, &[]).into_iter().map(|f| f.0)) { (&all.0[at].path, &all.0[at].source).hash(h) }
            }
        });
        Self { file: dir.join("routines").join(file), key }
    }

    fn read(&self) -> Option<Choice> {
        let text = fs::read_to_string(&self.file).ok()?;
        let mut lines = text.lines();
        if lines.next() != Some(&self.key) { return None }
        let chosen = lines.map(|line| line.split_once('\t').map(|(path, why)| Chosen { path: path.trim_end_matches("()").into(), why: why.into(), called: path.ends_with("()") })).collect::<Option<_>>()?;
        Some(Choice { chosen, settled: true, ..Choice::default() })
    }

    /// Failing to write it is no reason to fail a build.
    fn write(&self, choice: &Choice) {
        let text: String = std::iter::once(self.key.clone()).chain(choice.chosen.iter().map(|c| format!("{}{}\t{}", c.path, if c.called { "()" } else { "" }, c.why))).map(|line| line + "\n").collect();
        let new = self.file.with_extension(std::process::id().to_string());
        let _ = fs::create_dir_all(self.file.parent().unwrap()).and_then(|()| fs::write(&new, text)).and_then(|()| fs::rename(&new, &self.file));
    }
}

/// A function of the program, with its source but for comments and spaces, the size of that, and whether it has a loop.
struct Function { path: String, file: String, source: String, size: usize, has_loop: bool, written: Vec<Call>, calls: Vec<(usize, usize)>, generic: bool }

/// A call as it is written, such as `Pages::take`, and in how many loops it is.
struct Call { name: String, loops: usize }

/// The modules whose functions can become routines: those of the program, and those of the library that the compiler
/// isn't made of.
pub(super) fn modules(q: &Questions) -> HashSet<&str> {
    let compiler: HashSet<&str> = Functions::compiler(q).iter().map(|f| f.name.as_str()).collect();
    q.files.iter().map(|f| f.name.as_str()).filter(|name| !compiler.contains(name) && *name != MODULE).collect()
}

/// The functions of the program, each with those that it calls and in how many loops, and which ones
/// have native code of their own already. Then the types that generic ones are called with, and `main`, if the
/// start of the program is another function that calls it.
pub(super) struct Functions(Vec<Function>, HashSet<usize>, Vec<String>, Option<usize>);

/// To find functions by the end of their names. A file only knows those that it imports.
struct Names<'a> { by_name: BTreeMap<String, Vec<usize>>, imports: BTreeMap<&'a str, &'a [String]>, seen: BTreeMap<String, HashSet<String>> }

impl<'a> Names<'a> {
    fn of(q: &'a Questions, all: &[Function]) -> Self {
        let mut by_name: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        for (i, f) in all.iter().enumerate() { by_name.entry(short(&f.path).to_owned()).or_default().push(i) }
        Self { by_name, imports: q.files.iter().map(|f| (f.name.as_str(), &f.imports[..])).collect(), seen: BTreeMap::new() }
    }

    /// The one function that a name can mean in a file. Those of the same file come first.
    fn find(&mut self, all: &[Function], name: &str, file: &str) -> Option<usize> {
        let named = self.by_name.get(short(name))?;
        let seen = self.seen.entry(file.to_owned()).or_insert_with(|| {
            let (mut seen, mut open) = (HashSet::default(), vec![file]);
            while let Some(name) = open.pop() { if seen.insert(name.to_owned()) { open.extend(self.imports.get(name).into_iter().flat_map(|i| i.iter().map(String::as_str))) } }
            seen
        });
        let fits = |i: &usize| all[*i].path.strip_suffix(name).is_some_and(|rest| rest.ends_with("::")) && seen.contains(&all[*i].file);
        let named: Vec<usize> = named.iter().copied().filter(fits).collect();
        let here: Vec<usize> = named.iter().copied().filter(|&i| all[i].file == file).collect();
        match (&here[..], &named[..]) { ([one], _) | ([], [one]) => Some(*one), _ => None }
    }
}

impl Functions {
    /// The files that the compiler is made of.
    fn compiler(q: &Questions) -> Vec<&files::Source> {
        let mut seen: HashSet<&str> = HashSet::default();
        let mut open: Vec<&str> = q.compiler.iter().map(String::as_str).collect();
        while let Some(name) = open.pop() {
            if !seen.insert(name) { continue }
            if let Some(file) = q.files.iter().find(|f| f.name == name) { open.extend(file.imports.iter().map(String::as_str)) }
        }
        q.files.iter().filter(|f| seen.contains(f.name.as_str())).collect()
    }

    /// Those of a program: of its files, and of the library's that the compiler isn't made of.
    fn of(q: &Questions) -> Self {
        let own = modules(q);
        let (mut all, mut registered) = (Vec::new(), Vec::new());
        // One of the library that the program gives a function to is as much the program's. Those that it calls have their
        // routines, or are written into it.
        for file in q.files.iter().filter(|f| !own.contains(f.name.as_str())) {
            let given = q.given.borrow();
            let of_file: Vec<_> = given.iter().filter(|path| path.contains('|')).filter_map(|path| function(path).strip_prefix(&file.name)?.strip_prefix("::")).collect();
            if of_file.is_empty() { continue }
            let ast = parse_file(&file.text);
            functions(&ast, &ast.roots, "", &mut |id, name| if of_file.contains(&&*name) { all.push(Function::of(&ast, id, file, &name)) });
        }
        for file in q.files.iter().filter(|f| own.contains(f.name.as_str()) && f.name != QUESTIONS) {
            let ast = parse_file(&file.text);
            functions(&ast, &ast.roots, "", &mut |id, name| all.push(Function::of(&ast, id, file, &name)));
            registered.extend(ast.decls.iter().filter_map(|d| match &d.kind.item {
                Item::Register(_, path) => path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::").strip_suffix("::native").map(|name| (file.name.clone(), name.to_owned())),
                _ => None,
            }));
        }
        let mut names = Names::of(q, &all);
        for i in 0..all.len() {
            let mut calls: Vec<(usize, usize)> = Vec::new();
            for call in &all[i].written {
                let Some(to) = names.find(&all, &call.name, &all[i].file) else { continue };
                match calls.iter_mut().find(|c| c.0 == to) { Some(c) => c.1 = c.1.max(call.loops), None => calls.push((to, call.loops)) }
            }
            all[i].calls = calls;
        }
        let registered = registered.iter().filter_map(|(file, name)| names.find(&all, name, file)).collect();
        let main = all.iter().position(|f| q.main_fits.get() && f.path == q.exports[0]);
        Self(all, registered, q.given.borrow().iter().cloned().collect(), main)
    }

    fn at(&self, path: &str) -> Option<usize> { self.0.iter().position(|f| f.path == function(path)) }

    /// What can become routines for one function: itself, or if it is generic, itself for each list of types.
    fn closed(&self, at: usize) -> Vec<String> {
        let f = &self.0[at];
        if !f.generic && !self.2.iter().any(|path| path.contains('|') && function(path) == f.path) { return vec![f.path.clone()] }
        self.2.iter().filter(|path| function(path) == f.path).cloned().collect()
    }

    /// Whether a function is a routine already, and if it is generic, for all its types.
    fn is_own(&self, at: usize, own: &[String]) -> bool {
        let all = self.closed(at);
        !all.is_empty() && all.iter().all(|path| own.contains(path))
    }

    /// What `from` calls and what that calls, but for what the routines `own` call. With the number of
    /// loops around the call, where it has the most.
    fn reached(&self, from: usize, own: &[String]) -> Vec<(usize, usize)> {
        let mut found: Vec<(usize, usize)> = Vec::new();
        let mut open = vec![(from, 0)];
        while let Some((at, around)) = open.pop() {
            for &(to, loops) in &self.0[at].calls {
                let loops = around + loops;
                if to == from || self.1.contains(&to) || self.is_own(to, own) { continue }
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

    /// With one more routine, if there is one to try.
    fn next(&self, stuck: &Stuck, choice: &Choice) -> Option<Choice> {
        let own: Vec<_> = choice.chosen.iter().map(|c| c.path.clone()).collect();
        let free = |f: usize| self.closed(f).into_iter().find(|path| !own.contains(path) && !choice.useless.contains(path));
        let (found, why, trial) = match stuck {
            Stuck::NoHelp => return None,
            Stuck::CallsItself(name, file) => (self.named(name, file).and_then(free), "it calls itself".into(), None),
            Stuck::TooLarge(whole) => (self.3.filter(|&m| self.0[m].path == *whole).and_then(free).or_else(|| self.parts(whole, &own).into_iter().find_map(|f| free(f.0))), format!("`{}` with it would be too much for one proof", shown(whole)), None),
            Stuck::Much(whole, steps) => (
                self.parts(whole, &own).into_iter().filter(|&(at, loops)| loops == 0 || self.loops(at)).take(TRIED).find_map(|f| free(f.0)),
                format!("the proof about `{}` with it takes {} million steps, and one may take {}", shown(whole), steps / 1_000_000, STEPS / 1_000_000),
                Some((whole.clone(), *steps)),
            ),
        };
        let path = found?;
        let mut next = Choice { newest: Some(path.clone()), trial, ..choice.clone() };
        let called = self.at(&path).is_some_and(|at| super::takes_brackets(&self.0[at].source));
        next.chosen.push(Chosen { path, why, called });
        let order = self.in_order(&next.chosen.iter().map(|c| c.path.clone()).collect::<Vec<_>>());
        next.chosen.sort_by_key(|c| order.iter().position(|path| *path == c.path));
        Some(next)
    }

    /// The one function of this name that a file has or gets to.
    fn named(&self, name: &str, file: &str) -> Option<usize> {
        let here = |i: &usize| self.0[*i].file == file;
        let all: BTreeSet<usize> = (0..self.0.len()).filter(here).flat_map(|i| self.reached(i, &[]).into_iter().map(|f| f.0).chain([i])).collect();
        let mut found = all.into_iter().filter(|&i| self.0[i].path.strip_suffix(name).is_some_and(|rest| rest.ends_with("::")));
        let first = found.next()?;
        found.next().is_none().then_some(first)
    }

    /// Whether it has a loop, or something that it calls.
    fn loops(&self, at: usize) -> bool { self.0[at].has_loop || self.reached(at, &[]).iter().any(|f| self.0[f.0].has_loop) }

    /// What a function calls and in how many loops, the best first: what is in the fewest, since a call costs
    /// something, and then the largest.
    fn parts(&self, from: &str, own: &[String]) -> Vec<(usize, usize)> {
        let Some(from) = self.at(from) else { return vec![] };
        let mut all = self.reached(from, own);
        all.sort_by_cached_key(|&(at, loops)| (loops, Reverse(self.whole_size(at, own))));
        all
    }

    /// What another one calls comes first, as its code has to be there by then.
    fn in_order(&self, own: &[String]) -> Vec<String> {
        let mut out = Vec::new();
        fn add(all: &Functions, own: &[String], path: &String, out: &mut Vec<String>, depth: usize) {
            if out.contains(path) || depth > own.len() { return }
            if let Some(at) = all.at(path) {
                for f in all.reached(at, &[]) { for next in own.iter().filter(|next| function(next) == all.0[f.0].path && *next != path) { add(all, own, next, out, depth + 1) } }
            }
            if !out.contains(path) { out.push(path.clone()) }
        }
        for path in own { add(self, own, path, &mut out, 0) }
        out
    }
}

impl Function {
    fn of(ast: &Ast<'_>, id: DeclId, file: &files::Source, name: &str) -> Self {
        let whole = ast[id].span;
        let inside = |s: Span, of: Span| of.start <= s.start && s.end <= of.end;
        let rounds: Vec<Span> = ast.stmts.iter().filter(|s| inside(s.span, whole)).filter_map(|s| match s.kind { Stmt::While(..) | Stmt::For { .. } => Some(s.span), _ => None }).collect();
        let mut written = Vec::new();
        let mut size = 0;
        for e in ast.exprs.iter().filter(|e| inside(e.span, whole)) {
            size += 1;
            let name = match &e.kind {
                Expr::Path(p) => p.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"),
                Expr::Project(_, n) => ast[n.kind].to_owned(),
                _ => continue,
            };
            written.push(Call { name, loops: rounds.iter().filter(|r| inside(e.span, **r)).count() });
        }
        let generic = matches!(&ast[id].kind.item, Item::Fn(h, ..) if h.params.iter().any(|p| p.kind.generic));
        let source = file.text[whole.start as usize..whole.end as usize].lines().flat_map(|line| line.split("//").next().unwrap().split_whitespace()).collect::<Vec<_>>().join(" ");
        Self { path: format!("{}::{name}", file.name), file: file.name.clone(), source, size, has_loop: !rounds.is_empty(), written, calls: vec![], generic }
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
