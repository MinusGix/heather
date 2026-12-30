//! Which declarations of a file are another term after a rewrite?
//!
//!     cargo run --release -p heather-k1-modules --example same_terms -- --cache DIR OLD_ROOT OLD_FILE NEW_ROOT NEW_FILE
//!
//! `scripts/respell` asks this for each file that it has changed. A line `declaration statement|definition|proof`,
//! tab-separated, says what is different. Terms are compared after reducing every λ that is applied, as
//! `scripts/same-terms` does, and a constant is the same if it has the same module and name. It is deleted with
//! the pass.
use heather_k1::{Decl, Expr, Node};
use heather_k1_modules::{Build, build_files, files};
use std::{collections::{HashMap, HashSet}, path::Path, process::ExitCode};

/// The theorems that got another name in the pass. Both names have the same proof.
const RENAMED: &[(&str, &str)] = &[("iff_refl", "Iff::refl"), ("iff_sym", "Iff::symm"), ("iff_trans", "Iff::trans")];

#[derive(Default)]
struct Terms {
    /// The two modules that are compared. One can be a copy with another name.
    own: [String; 2],
    names: HashMap<(String, String), u32>,
    /// Each term that was made, once. So equal ones are the same allocation, and comparing two is quick. Without this,
    /// two that share many parts are compared again for each way to such a part.
    made: HashSet<Expr>,
    /// By the allocation of the old term, which lives as long as its build.
    reduced: HashMap<(usize, *const Node), Expr>,
    put: HashMap<(Expr, Expr, u32), Expr>,
    shifted: HashMap<(Expr, u32, u32), Expr>,
}

type Error = Box<dyn std::error::Error>;
type Result<T> = std::result::Result<T, heather_k1::Error>;

impl Terms {
    fn once(&mut self, e: Expr) -> Expr {
        if let Some(x) = self.made.get(&e) { return x.clone() }
        self.made.insert(e.clone());
        e
    }

    /// The term with every λ applied, and one number for each name.
    fn reduce(&mut self, of: usize, slots: &dyn Fn(u32) -> (String, String), e: &Expr) -> Result<Expr> {
        let key = (of, &**e as *const Node);
        if let Some(x) = self.reduced.get(&key) { return Ok(x.clone()) }
        let node = e.map(self, |t, x, _| t.reduce(of, slots, x), |_, l| Ok(l.clone()))?;
        let result = match node {
            Node::Const(id, ls) => {
                let (module, name) = slots(id);
                let name = RENAMED.iter().find(|x| x.0 == name && module == "std::core::logic").map_or(name, |x| x.1.to_owned());
                let module = if module == self.own[of] { String::new() } else { module };
                let next = self.names.len() as u32;
                Node::Const(*self.names.entry((module, name)).or_insert(next), ls).expr()
            }
            Node::App(f, x) => self.apply(f, x)?,
            other => other.expr(),
        };
        let result = self.once(result);
        self.reduced.insert(key, result.clone());
        Ok(result)
    }

    fn apply(&mut self, f: Expr, x: Expr) -> Result<Expr> {
        if let Node::Lam(_, body) = &*f { return self.instantiate(&body.clone(), &x, 0) }
        Ok(self.once(Node::App(f, x).expr()))
    }

    fn shift(&mut self, e: &Expr, by: u32, under: u32) -> Result<Expr> {
        if by == 0 || e.loose_bvars() <= under as u64 { return Ok(e.clone()) }
        if let Node::Var(i) = **e { return Ok(self.once(Node::Var(i + by).expr())) }
        let key = (e.clone(), by, under);
        if let Some(x) = self.shifted.get(&key) { return Ok(x.clone()) }
        let result = e.map(self, |t, x, d| t.shift(x, by, under + d), |_, l| Ok(l.clone()))?.expr();
        let result = self.once(result);
        self.shifted.insert(key, result.clone());
        Ok(result)
    }

    /// `e` with `x` for the variable `at`, where a λ that is applied by that is reduced too.
    fn instantiate(&mut self, e: &Expr, x: &Expr, at: u32) -> Result<Expr> {
        if e.loose_bvars() <= at as u64 { return Ok(e.clone()) }
        if let Node::Var(i) = **e { return if i == at { self.shift(x, at, 0) } else { Ok(self.once(Node::Var(i - 1).expr())) } }
        let key = (e.clone(), x.clone(), at);
        if let Some(y) = self.put.get(&key) { return Ok(y.clone()) }
        let result = match e.map(self, |t, y, d| t.instantiate(y, x, at + d), |_, l| Ok(l.clone()))? {
            Node::App(f, y) => self.apply(f, y)?,
            other => other.expr(),
        };
        let result = self.once(result);
        self.put.insert(key, result.clone());
        Ok(result)
    }
}

/// What a declaration says, and its value.
fn parts(decl: &Decl) -> Option<(&Expr, &Expr, bool)> {
    match decl { Decl::Def { ty, body, reducible, .. } => Some((ty, body, *reducible)), _ => None }
}

fn compare(old: &Build, new: &Build, names: [&str; 2]) -> std::result::Result<Vec<(String, &'static str)>, Error> {
    let segments = [(old, names[0]), (new, names[1])].map(|(build, name)| build.modules.get(name).ok_or_else(|| format!("no module {name}")));
    let [a, b] = segments;
    let (a, b) = (a?, b?);
    let mut found = vec![];
    let mut terms = Terms { own: names.map(str::to_owned), ..Terms::default() };
    let slots = |of: usize| move |id: u32| {
        let s = [a, b][of].symbol(id).expect("slot");
        (s.module.clone(), s.name.clone())
    };
    let mut reduced = |of: usize, e: &Expr| terms.reduce(of, &slots(of), e).map_err(|e| format!("{e:?}"));
    // Helpers of a declaration can come and go, and then it is another term.
    let old: HashMap<_, _> = a.declarations().iter().enumerate().map(|(i, x)| (&x.name, (i, x))).collect();
    let kept: HashSet<_> = b.declarations().iter().map(|y| &y.name).collect();
    found.extend(a.declarations().iter().filter(|x| !kept.contains(&x.name)).map(|x| (x.name.clone(), "statement")));
    for (j, y) in b.declarations().iter().enumerate() {
        let Some(&(i, x)) = old.get(&y.name).filter(|(_, x)| x.univ_params == y.univ_params) else { found.push((y.name.clone(), "statement")); continue };
        if reduced(0, a.row_ty(i)?)? != reduced(1, b.row_ty(j)?)? { found.push((y.name.clone(), "statement")); continue }
        if (x.unfolding, x.proof) == (y.unfolding, y.proof) && names[0] == names[1] { continue }
        let (Some(p), Some(q)) = (a.id(names[0], &x.name), b.id(names[1], &x.name)) else { continue };
        let (Some(p), Some(q)) = (a.body(p)?, b.body(q)?) else { continue };
        if let (Some((_, p, open)), Some((_, q, still))) = (parts(p), parts(q)) {
            let same = reduced(0, p)? == reduced(1, q)?;
            if !same || open != still { found.push((y.name.clone(), if open { "definition" } else { "proof" })); }
        }
    }
    Ok(found)
}

fn run() -> std::result::Result<(), Error> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [flag, cache, old_root, old, new_root, new] = &args[..] else { return Err("expected --cache DIR OLD_ROOT OLD_FILE NEW_ROOT NEW_FILE".into()) };
    if flag != "--cache" { return Err("expected --cache".into()) }
    let read = |root: &str, file: &str| -> std::result::Result<_, Error> {
        let file = Path::new(file).canonicalize()?;
        // A folder outside of `lib` imports from it.
        let sources = files::discover_all(&[&file], files::Roots::new(Path::new(root), &Ok("lib".into()))?)?;
        let name = sources.iter().find(|s| s.path == file).ok_or("no source")?.name.clone();
        Ok((build_files(Path::new(cache), &sources)?, name))
    };
    let ((old, a), (new, b)) = (read(old_root, old)?, read(new_root, new)?);
    for (name, what) in compare(&old, &new, [&a, &b])? { println!("{name}\t{what}"); }
    Ok(())
}

fn main() -> ExitCode {
    heather_elab_v2_arena::LENIENT.store(true, std::sync::atomic::Ordering::Relaxed);
    match heather_k1::nesting::deep(run_shown) { true => ExitCode::SUCCESS, false => ExitCode::from(2) }
}

fn run_shown() -> bool {
    match run() { Ok(()) => true, Err(e) => { eprintln!("{e}"); false } }
}
