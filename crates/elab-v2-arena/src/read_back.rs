//! Whether the printer's text means the term it was made from.
use super::*;
use heather_k1::hash::HashSet;
use std::collections::BTreeSet;

/// How the statement of a declaration prints, and what became of the text.
pub struct ReadBack {
    pub text: String,
    /// What the text says instead, or why it says nothing.
    pub problem: Option<String>,
}

impl Module {
    /// Print the type of a declaration as it would show in `scope`, such as
    /// `Nat::`, and elaborate the text again there. Nothing is published.
    pub fn read_back(&mut self, id: u32, scope: &str) -> std::result::Result<ReadBack, Error> {
        let before = std::mem::replace(&mut self.scope, scope.to_owned());
        // A proof by order tactics also decides what `+` means in its statement.
        let ordered = self.is_ordered(id).map_err(|e| *e)?;
        if let Some(state) = &mut self.tactics { state.use_order = ordered; }
        let result = self.printed(id).map(|text| {
            let mut read = self.reread(id, &text);
            // `xs[i]` in a statement has a proof to find.
            if read.as_ref().is_err_and(|e| e.message == tactics::SYNC) && let Some(mut state) = self.tactics.take() {
                let ready = self.sync_tactics_env(&mut state);
                state.dispatching = true;
                self.tactics = Some(state);
                read = ready.and_then(|()| self.reread(id, &text));
                self.tactics.as_mut().unwrap().dispatching = false;
            }
            let problem = read.unwrap_or_else(|e| {
                let at = text.get(e.span.start.saturating_sub(self.preamble(id).len() as u32) as usize..).unwrap_or("");
                let near: String = at.chars().take(40).collect();
                Some(format!("{} at `{near}`", e.message))
            });
            ReadBack { text, problem }
        });
        self.scope = before;
        if let Some(state) = &mut self.tactics { state.use_order = false; }
        result.map_err(|e| *e)
    }

    fn preamble(&self, id: u32) -> String {
        let levels: Vec<_> = (0..self.arity(id)).map(|i| format!("u{i}")).collect();
        if levels.is_empty() { "axiom it_says".into() } else { format!("axiom it_says.[{}]", levels.join(", ")) }
    }

    fn is_ordered(&self, id: u32) -> Result<bool> {
        let Some(state) = &self.tactics else { return Ok(false) };
        let (Some(order), Some(omega)) = (&state.order, &state.omega) else { return Ok(false) };
        let mut a = Arena::default();
        a.reset();
        a.levels.assume(self.arity(id));
        let mut todo = vec![self.statement(id, &mut a)?];
        let mut seen = HashSet::default();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            match a.get(x) {
                Global(id, _) if order.ops.contains(&id) => return Ok(![omega.add, omega.mul, omega.le, omega.lt].contains(&id)),
                node => todo.extend(node.children()),
            }
        }
        Ok(false)
    }

    // The declared type, with its own universe parameters.
    fn statement(&self, id: u32, a: &mut Arena) -> Result<E> {
        let levels = (0..self.arity(id)).map(|i| a.levels.put(k::LevelExpr::param(i))).collect::<Result<_>>()?;
        let levels = a.levels.list(levels)?;
        let ty = self.arena().decl_type(id).map_err(|_| "unknown declaration")?;
        a.import(self, ty, levels, 0)
    }

    fn printed(&self, id: u32) -> Result<String> {
        let mut a = Arena::default();
        a.reset();
        a.levels.assume(self.arity(id));
        let ty = self.statement(id, &mut a)?;
        let modes = self.modes.get(&id).map_or(&[][..], Vec::as_slice);
        Ok(print::Printer::new(self, &mut a, None, vec![]).statement(ty, |i| modes.get(i).is_some_and(|p| p.mode == Mode::Inst)))
    }

    /// The definitions in a term that stand for types, and those behind them.
    fn type_names(&self, a: &Arena, x: E) -> std::collections::BTreeSet<u32> {
        let (mut seen, mut todo, mut found, mut behind) = (HashSet::default(), vec![x], BTreeSet::new(), vec![]);
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            match a.get(x) {
                Global(id, _) => if self.names_type(id) && found.insert(id) { behind.push(id); },
                node => todo.extend(node.children()),
            }
        }
        let db = self.arena();
        while let Some(id) = behind.pop() {
            let Some(&Some(body)) = self.definitions.get(id as usize) else { continue };
            let (mut seen, mut todo) = (HashSet::default(), vec![body]);
            while let Some(x) = todo.pop() {
                if !seen.insert(x) { continue }
                let Some(node) = db.view(x) else { continue };
                let id = node.operands[0];
                if node.tag == k1_arena::Tag::Const && self.names_type(id) && found.insert(id) { behind.push(id); }
                todo.extend(node.children());
            }
        }
        found
    }

    fn reread(&self, id: u32, text: &str) -> Result<Option<String>> {
        let source = format!("{}{text};", self.preamble(id));
        let ast = s::parse_file(&source);
        if let Some(e) = ast.errors.first() { return Err(Box::new(Error { span: e.span, message: e.describe(&source), .."".into() })) }
        let &[root] = &ast.roots[..] else { return Err("more than one declaration".into()) };
        let Item::Axiom(h, t) = &ast[root].kind.item else { return Err("not a statement".into()) };
        let mut a = Arena::default();
        a.reset();
        a.levels.bind(&ast, &[h])?;
        let (mut ctx, mut children) = (vec![], vec![]);
        let mut el = Elab::new(&ast, self, &mut a, &mut ctx, &mut children);
        el.params(&h.params, 0)?;
        let (mut found, _) = el.ty(*t, 0)?;
        el.a.finish_statement(self)?;
        el.resolve()?;
        el.all_filled()?;
        for (_, ty) in std::mem::take(el.ctx).into_iter().rev() { found = el.a.put(Pi(ty, found))?; }
        a.levels.generalize()?;
        a.finish()?;
        let found = a.zonk(found)?;
        let given = self.statement(id, &mut a)?;
        let places = differing(self, &mut a, given, found);
        let Some(first) = places.first() else { return Ok(None) };
        // Another way to write the same statement is fine, such as a sum for its
        // value, or what a type name stands for. A type name that the
        // statement doesn't have in that place is not.
        let place = if a.ask_same(self, given, found)? != Some(true) { first } else {
            let Some(named) = places.iter().find(|(x, y, _)| !self.type_names(&a, *y).is_subset(&self.type_names(&a, *x)))
                else { return Ok(None) };
            named
        };
        let (x, y, depth) = *place;
        let names: Vec<_> = (0..depth).map(|i| format!("v{i}")).collect();
        let mut show = |t| print::Printer::new(self, &mut a, Some(&ast), names.clone()).show(t, 200);
        let (x, y) = (show(x), show(y));
        Ok(Some(if x == y { format!("another `{x}`") } else { format!("`{y}` instead of `{x}`") }))
    }
}

/// The places where two terms differ, and how many variables each is under. Any
/// two proofs in bars are the same.
pub(super) fn differing(module: &Module, a: &mut Arena, x: E, y: E) -> Vec<(E, E, u32)> {
    let (mut seen, mut found) = (HashSet::default(), vec![]);
    let mut todo = vec![(x, y, 0)];
    while let Some((x, y, depth)) = todo.pop() {
        if !seen.insert((x, y)) { continue }
        let (l, r) = (a.get(x), a.get(y));
        // Two proofs in bars are the same.
        if let (MkSquash(p, _), MkSquash(q, _)) = (l, r) { todo.push((p, q, depth)); continue }
        // `([a, b]: T)` has the type of the value, where the term is only the value.
        if let (None, Some(value)) = (typed(a, x), typed(a, y)) { todo.push((x, value, depth)); continue }
        let same = match (l, r) {
            (Zero, Lit(0)) | (Lit(0), Zero) => true,
            (Sort(l), Sort(r)) | (Unit(l), Unit(r)) | (Triv(l), Triv(r)) | (Empty(l), Empty(r)) | (SEmpty(l), SEmpty(r)) => equal(a, l, r),
            (Global(i, l), Global(j, r)) | (Rec(i, l), Rec(j, r)) => {
                let (l, r) = (a.levels.args(l).to_vec(), a.levels.args(r).to_vec());
                i == j && l.len() == r.len() && l.into_iter().zip(r).all(|(l, r)| equal(a, l, r))
            }
            _ if l.children().len() == 0 => l == r,
            _ => std::mem::discriminant(&l) == std::mem::discriminant(&r),
        };
        if !same { found.push((x, y, depth)); continue }
        if let (App(f, _), App(g, _)) = (l, r) && a.call_takes_bars(module, f) {
            todo.push((f, g, depth));
            continue
        }
        let mut parts = vec![];
        let mut others = r.children();
        let _ = l.map(|x, by| { parts.push((x, others.next().unwrap(), depth + by)); Ok(x) });
        todo.extend(parts.into_iter().rev());
    }
    found
}

/// The value in `(x: T)`, which is a `let` for that value.
fn typed(a: &mut Arena, t: E) -> Option<E> {
    let App(f, x) = a.get(t) else { return None };
    let Lam(_, body) = a.get(f) else { return None };
    (a.shift(x, 1).ok()? == body).then_some(x)
}

fn equal(a: &mut Arena, x: u32, y: u32) -> bool {
    matches!((a.levels.tactic_level(x), a.levels.tactic_level(y)), (Ok(x), Ok(y)) if x == y)
}
