//! Counts the places in proofs that `docs/library/working-on-goals-design.md`
//! is about: `cargo run --release -p heather-syntax-v2 --example goal_shapes -- lib/std`.
//! With a second argument it lists the places of the rows that contain it.
use heather_syntax_v2::*;
use std::collections::BTreeMap;

type Rows = BTreeMap<String, Vec<String>>;

struct Walk<'a> { ast: &'a Ast<'a>, src: &'a str, file: &'a str, rows: &'a mut Rows }

fn files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    if dir.is_file() { out.push(dir.into()); return }
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() { files(&p, out) } else if p.extension().is_some_and(|x| x == "hthr") { out.push(p) }
    }
}

impl Walk<'_> {
    fn text(&self, i: ExprId) -> String {
        let s = self.ast[i].span;
        self.src[s.start as usize..s.end as usize].split_whitespace().collect::<Vec<_>>().join(" ")
    }
    fn lines(&self, i: ExprId) -> usize {
        let s = self.ast[i].span;
        self.src[s.start as usize..s.end as usize].matches('\n').count() + 1
    }
    fn note(&mut self, row: impl Into<String>, i: ExprId) {
        let line = self.src[..self.ast[i].span.start as usize].matches('\n').count() + 1;
        let text: String = self.text(i).chars().take(150).collect();
        self.rows.entry(row.into()).or_default().push(format!("{}:{line}: {text}", self.file));
    }
    fn plain(&self, mut i: ExprId) -> ExprId {
        loop {
            match &self.ast[i].kind {
                Expr::Group(x) => i = *x,
                Expr::Block(ss, Some(x)) if ss.is_empty() => i = *x,
                _ => return i,
            }
        }
    }
    fn name(&self, i: ExprId) -> String {
        match &self.ast[i].kind {
            Expr::Path(p) => p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::"),
            Expr::Project(x, f) => format!("{}.{}", self.name(*x), self.ast[f.kind]),
            Expr::Unary(Unary::Explicit, x) | Expr::Group(x) | Expr::Generic(x, ..) | Expr::Universes(x, _) => self.name(*x),
            _ => String::new(),
        }
    }
    /// A tactic without arguments, or `Refl()`.
    fn tactic(&self, i: ExprId) -> Option<String> {
        let i = self.plain(i);
        match &self.ast[i].kind {
            Expr::By(_) => Some(self.text(i)),
            Expr::Call(h, args) if args.is_empty() && self.name(*h) == "Refl" => Some("Refl()".into()),
            _ => None,
        }
    }
    /// How many of these goals have the same proof by a tactic.
    fn repeated(&self, goals: &[ExprId]) -> (usize, String) {
        let mut seen: BTreeMap<String, usize> = BTreeMap::new();
        for &g in goals { if let Some(t) = self.tactic(g) { *seen.entry(t).or_default() += 1; } }
        seen.into_iter().map(|(t, n)| (n, t)).max().unwrap_or_default()
    }
    fn expr(&mut self, i: ExprId) {
        match &self.ast[i].kind {
            Expr::Group(x) | Expr::Unary(_, x) | Expr::Project(x, _) | Expr::Try(x) | Expr::By(x) | Expr::Universes(x, _) => self.expr(*x),
            Expr::Sort(Some(x)) => self.expr(*x),
            Expr::Tuple(xs) => for &x in xs { self.expr(x) },
            Expr::Lambda(_, b) => self.expr(*b),
            Expr::Binary(_, a, b) => { self.expr(*a); self.expr(*b) }
            Expr::Generic(f, args, _) => { self.expr(*f); for a in args { self.expr(a.kind.value) } }
            Expr::Call(f, args) => {
                let name = self.name(*f);
                let values: Vec<_> = args.iter().map(|a| a.kind.value).collect();
                self.call(i, &name, &values);
                self.expr(*f);
                for v in values { self.expr(v) }
            }
            Expr::If { cond, yes, no, .. } => for x in [cond, yes, no] { self.expr(*x) },
            Expr::Match(x, _, motive, arms) => {
                let bodies: Vec<_> = arms.iter().map(|a| a.kind.body).collect();
                let (n, t) = self.repeated(&bodies);
                if n > 1 { self.note(format!("match: the same tactic in {} arms ({})", if n == bodies.len() { "all" } else { "several" }, t.split('(').next().unwrap()), i) }
                if n > 1 && !matches!(self.ast[bodies[0]].kind, Expr::Match(..)) { self.note("match, any with a repeated tactic", i) }
                if motive.is_some() { self.note("match with a written motive", i) }
                self.expr(*x);
                for b in bodies { self.expr(b) }
            }
            Expr::Corec { init, .. } => self.expr(*init),
            Expr::Block(ss, tail) => {
                for &s in ss {
                    match &self.ast[s].kind {
                        Stmt::Bind { value, .. } => self.expr(*value),
                        Stmt::Assign(a, b) | Stmt::While(a, b) => { self.expr(*a); self.expr(*b) }
                        Stmt::Return(Some(x)) | Stmt::Eval(x) => self.expr(*x),
                        Stmt::For { iter, body, .. } => { self.expr(*iter); self.expr(*body) }
                        _ => {}
                    }
                }
                if let Some(t) = tail { self.expr(*t) }
            }
            _ => {}
        }
    }
    fn call(&mut self, i: ExprId, name: &str, args: &[ExprId]) {
        let last = name.rsplit("::").next().unwrap().rsplit('.').next().unwrap();
        if name == ":calc" { self.note("calc", i); return }
        let (n, t) = self.repeated(args);
        if n > 1 {
            let t = t.split('(').next().unwrap().to_owned();
            let what = if name == "AnonCtor" { "⟨…⟩" } else if last == "mk" || last.starts_with(char::is_uppercase) { "constructor" } else { "lemma" };
            self.note(format!("{what}: the same tactic for several arguments ({t})"), i);
        }
        // An argument that is a proof of its own size.
        let long: Vec<_> = args.iter().filter(|&&a| self.lines(a) > 2).collect();
        if !long.is_empty() && name != "AnonCtor" && !name.starts_with(':') && last != "mk" {
            let at_end = long.len() == 1 && args.last() == long.first().copied();
            self.note(format!("call with long arguments: {}", if at_end { "one, the last" } else if long.len() == 1 { "one, not the last" } else { "several" }), i);
        }
        match last {
            "J" if args.len() >= 2 => {
                let mut m = self.plain(args[0]);
                while let Expr::Lambda(_, b) = &self.ast[m].kind { m = self.plain(*b) }
                let kind = match &self.ast[m].kind {
                    Expr::Binary(Binary::Eq, ..) => "an equation",
                    Expr::Binary(Binary::Arrow, ..) => "an implication",
                    Expr::Binary(..) => "an order or a connective",
                    Expr::Call(h, _) => if self.name(*h) == "Id" { "an equation" } else { "another predicate" },
                    _ => "something else",
                };
                self.note(format!("J with a motive: {kind}"), i);
            }
            "rw" => self.note("by rw", i),
            "rw_then" => self.note("by rw_then", i),
            _ if last.contains("respect") => self.note("lemma named *respect*", i),
            _ if last.ends_with("_congr") || last.starts_with("cong") => self.note(format!("congruence lemma: {}", if name.starts_with("K.") || name.contains('.') { "of a class" } else { "other" }), i),
            _ if ["trans", "same_trans", "req_trans", "join"].contains(&last) || last.ends_with("eq_trans") => self.note("transitivity of = or ≈", i),
            _ if last.contains("trans") && (last.contains("le") || last.contains("lt")) || last.contains("lt_of_lt") || last.contains("lt_of_le") || last.contains("le_of_lt_of") || last.contains("lt_le") || last.contains("le_lt") => {
                let of = if name.contains('.') { "of a class" } else if self.file.contains("/rat") || last.starts_with('r') { "rationals" } else { "Nat, Int and others" };
                self.note(format!("order step: {of}"), i);
            }
            _ => {}
        }
    }
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (mut paths, mut rows) = (vec![], Rows::new());
    files(std::path::Path::new(&args[0]), &mut paths);
    paths.sort();
    let mut theorems = 0;
    for p in &paths {
        let src = std::fs::read_to_string(p).unwrap();
        let ast = parse_file(&src);
        let file = p.to_string_lossy();
        for d in &ast.decls {
            let Item::Theorem(_, _, body) = &d.kind.item else { continue };
            theorems += 1;
            Walk { ast: &ast, src: &src, file: &file, rows: &mut rows }.expr(*body);
        }
    }
    println!("{} files, {theorems} theorems", paths.len());
    for (row, at) in &rows {
        let mut files: Vec<_> = at.iter().map(|x| x.split(':').next().unwrap()).collect();
        files.dedup();
        println!("{:6} in {:3} files  {row}", at.len(), files.len());
        if args.get(1).is_some_and(|w| row.contains(w.as_str())) { for x in at { println!("        {x}") } }
    }
}
