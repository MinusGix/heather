//! Canonicalize `And<P, Q>`, `Or<P, Q>`, `Iff<P, Q>`, and `Pair<A, B>` to
//! `P ∧ Q`, `P ∨ Q`, `P ↔ Q`, and `A × B` while preserving precedence,
//! associativity, and comments.
use super::*;
use crate::hash::{HashMap, HashSet};

#[derive(Clone, Copy)]
struct Around {
    least: u8,
    follow: Option<u8>,
    base: bool,
    /// The immediately following operator is `×`, which `&mut` yields to.
    follow_times: bool,
}

const FREE: Around = Around { least: 0, follow: None, base: false, follow_times: false };

#[derive(Default)]
struct Edit {
    before: String,
    text: Option<&'static str>,
    after: String,
}

fn slot_of(word: &str) -> Option<usize> {
    match word {
        "And" => Some(0),
        "Or" => Some(1),
        "Iff" => Some(2),
        "Pair" => Some(3),
        _ => None,
    }
}

fn connective_spec(word: &str) -> Option<(usize, &'static str, u8, u8)> {
    match word {
        "And" => Some((0, " ∧ ", 4, 4)),
        "Or" => Some((1, " ∨ ", 3, 3)),
        "Iff" => Some((2, " ↔ ", 2, 3)),
        "Pair" => Some((3, " × ", 11, 11)),
        _ => None,
    }
}

fn power(op: Binary) -> (u8, u8) {
    use Binary::*;
    match op {
        Arrow => (1, 1),
        Iff => (2, 3),
        Disj => (3, 3),
        Or => (3, 4),
        Conj => (4, 4),
        And => (4, 5),
        Eq | Ne | Lt | Le | Gt | Ge | Divides => (5, 6),
        Add | Sub => (10, 11),
        Mul | Div | Rem => (11, 12),
        Then | Compose => (12, 13),
    }
}

pub(crate) fn rewrite(source: &str, ast: &Ast<'_>) -> Option<String> {
    if !ast.symbols.iter().any(|s| slot_of(s).is_some()) {
        return None;
    }
    let mut r = Rewriter::new(source, ast);
    for &root in &ast.roots {
        r.decl(root);
    }
    r.changed.then(|| r.finish())
}

struct Rewriter<'a> {
    source: &'a str,
    ast: &'a Ast<'a>,
    edits: HashMap<usize, Edit>,
    seen: HashSet<ExprId>,
    changed: bool,
    declared_end: [u32; 4],
    shadowed: [bool; 4],
    each: HashSet<ExprId>,
    ranges: HashSet<ExprId>,
    not_in: HashSet<ExprId>,
    borrow_mut: HashSet<ExprId>,
    arg_mode: HashSet<ExprId>,
    open_range: HashMap<ExprId, bool>,
    decreasing: HashSet<ExprId>,
    goals: HashSet<ExprId>,
    signs: HashSet<ExprId>,
    actions: HashMap<ExprId, ExprId>,
    run_first: HashSet<ExprId>,
    binding_match: HashSet<ExprId>,
    views: HashSet<ExprId>,
    within_for: HashMap<ExprId, ExprId>,
    opaque_tys: HashSet<ExprId>,
    named_tuples: HashMap<ExprId, &'a [Node<Param>]>,
    fills: HashMap<ExprId, Vec<(Option<ExprId>, ExprId)>>,
    stmt_extra: HashMap<StmtId, Vec<ExprId>>,
    decl_extra: HashMap<DeclId, Vec<ExprId>>,
    sections: HashMap<DeclId, &'a [Node<Param>]>,
    methods: HashMap<u32, (&'a [Node<Param>], ExprId)>,
    signatures: HashSet<u32>,
    qualifiers: HashSet<u32>,
    defaults: HashMap<ExprId, ExprId>,
}

impl<'a> Rewriter<'a> {
    fn new(source: &'a str, ast: &'a Ast<'a>) -> Self {
        let mut r = Self {
            source,
            ast,
            edits: HashMap::default(),
            seen: HashSet::default(),
            changed: false,
            declared_end: [0; 4],
            shadowed: [false; 4],
            each: HashSet::default(),
            ranges: HashSet::default(),
            not_in: HashSet::default(),
            borrow_mut: HashSet::default(),
            arg_mode: HashSet::default(),
            open_range: HashMap::default(),
            decreasing: HashSet::default(),
            goals: HashSet::default(),
            signs: HashSet::default(),
            actions: HashMap::default(),
            run_first: HashSet::default(),
            binding_match: HashSet::default(),
            views: HashSet::default(),
            within_for: HashMap::default(),
            opaque_tys: HashSet::default(),
            named_tuples: HashMap::default(),
            fills: HashMap::default(),
            stmt_extra: HashMap::default(),
            decl_extra: HashMap::default(),
            sections: HashMap::default(),
            methods: HashMap::default(),
            signatures: HashSet::default(),
            qualifiers: HashSet::default(),
            defaults: ast.defaults.iter().copied().collect(),
        };
        for note in &ast.syntax {
            match note {
                Surface::Each(id, _) => { r.each.insert(*id); }
                Surface::Range(id, ..) | Surface::Over(id, _) => { r.ranges.insert(*id); }
                Surface::NotIn(id) => { r.not_in.insert(*id); }
                Surface::BorrowMut(id) => { r.borrow_mut.insert(*id); }
                Surface::ArgumentMode(id) => { r.arg_mode.insert(*id); }
                Surface::OpenRange(id, open_left) => { r.open_range.insert(*id, *open_left); }
                Surface::Decreasing(id, _) => { r.decreasing.insert(*id); }
                Surface::Goal(id, _) => { r.goals.insert(*id); }
                Surface::Sign(id) => { r.signs.insert(*id); }
                Surface::Action(id, value) => { r.actions.insert(*id, *value); }
                Surface::RunFirst(id, _) => { r.run_first.insert(*id); }
                Surface::BindingMatch(id) => { r.binding_match.insert(*id); }
                Surface::View(id) => { r.views.insert(*id); }
                Surface::WithinFor(id, _, ty) => { r.within_for.insert(*id, *ty); }
                Surface::Opaque(_, ty) => { r.opaque_tys.insert(*ty); }
                Surface::NamedTuple(id, params) => { r.named_tuples.insert(*id, params); }
                Surface::Fills(id, fs) => {
                    r.fills.insert(*id, fs.iter().map(|f| (f.ty, f.value)).collect());
                }
                Surface::LoopInvariant(id, e) | Surface::LoopMeasure(id, e) | Surface::Suffices(id, _, e) => {
                    r.stmt_extra.entry(*id).or_default().push(*e);
                }
                Surface::Extends(id, ps) | Surface::Class(id, ps) => {
                    r.decl_extra.entry(*id).or_default().extend(ps.iter().map(|p| p.0));
                }
                Surface::Decreases(id, e) | Surface::Depth(id, e)
                | Surface::GeneratorPrefix(id, e) | Surface::MetaTarget(id, e) => {
                    r.decl_extra.entry(*id).or_default().push(*e);
                }
                Surface::Section(id, params) => { r.sections.insert(*id, params); }
                Surface::Method(name, ps, ty) => { r.methods.insert(name.span.start, (ps, *ty)); }
                Surface::Signature(name) => { r.signatures.insert(name.span.start); }
                Surface::Qualifier(name, _) => { r.qualifiers.insert(name.span.start); }
                _ => {}
            }
        }
        for &root in &ast.roots {
            r.record_declared(root);
        }
        r
    }

    fn decl_name(&self, id: DeclId) -> Option<Name> {
        match &self.ast[id].kind.item {
            Item::Struct(h, ..) | Item::Inductive(h, ..) | Item::Coinductive(h, ..)
            | Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) => Some(h.name),
            _ => None,
        }
    }

    /// Record top-level declarations of `And`, `Or`, `Iff`, `Pair` so we never
    /// rewrite before or inside their own definitions.
    fn record_declared(&mut self, id: DeclId) {
        match &self.ast[id].kind.item {
            Item::Mutual(ids) => for &d in ids { self.record_declared(d); },
            Item::Namespace(n, ids) if self.ast[n.kind] == "section" => {
                for &d in ids { self.record_declared(d); }
            }
            _ => if let Some(name) = self.decl_name(id)
                && !self.qualifiers.contains(&name.span.start)
                && let Some(slot) = slot_of(self.ast[name.kind])
            {
                self.declared_end[slot] = self.declared_end[slot].max(self.ast[id].span.end);
            },
        }
    }

    fn collect_shadows(&self, ids: &[DeclId], shadowed: &mut [bool; 4]) {
        for &id in ids {
            match &self.ast[id].kind.item {
                Item::Mutual(inner) => self.collect_shadows(inner, shadowed),
                Item::Namespace(n, inner) if self.ast[n.kind] == "section" => {
                    self.collect_shadows(inner, shadowed);
                }
                _ => if let Some(name) = self.decl_name(id)
                    && !self.qualifiers.contains(&name.span.start)
                    && let Some(slot) = slot_of(self.ast[name.kind])
                {
                    shadowed[slot] = true;
                },
            }
        }
    }

    fn token(&self, start: u32) -> usize {
        self.ast.tokens.partition_point(|t| t.span.start < start)
    }

    fn first(&self, id: ExprId) -> usize { self.token(self.ast[id].span.start) }
    fn last(&self, id: ExprId) -> usize { self.token(self.ast[id].span.end) - 1 }
    fn kind(&self, i: usize) -> Kind { self.ast.tokens[i].kind }
    fn text(&self, i: usize) -> &'a str { &self.source[self.ast.tokens[i].span] }

    fn put(&mut self, i: usize, text: &'static str) {
        self.edits.entry(i).or_default().text = Some(text);
    }

    fn drop_tokens(&mut self, range: std::ops::RangeInclusive<usize>) {
        for i in range { self.put(i, ""); }
    }

    fn wrap(&mut self, id: ExprId) {
        let (first, last) = (self.first(id), self.last(id));
        self.edits.entry(first).or_default().before.push('(');
        self.edits.entry(last).or_default().after.push(')');
    }

    fn place_binary(&mut self, id: ExprId, left: u8, right: u8, is_times: bool, around: Around) -> (Around, Around) {
        if around.base || left < around.least || around.follow.is_some_and(|f| f >= right) {
            self.wrap(id);
            (
                Around { least: 0, follow: Some(left), base: false, follow_times: is_times },
                Around { least: right, follow: None, base: false, follow_times: false },
            )
        } else {
            (
                Around { least: around.least, follow: Some(left), base: false, follow_times: is_times },
                Around { least: right, follow: around.follow, base: false, follow_times: around.follow_times },
            )
        }
    }

    fn place_prefix(&mut self, id: ExprId, right: u8, around: Around) -> Around {
        if around.base || around.follow.is_some_and(|f| f >= right) {
            self.wrap(id);
            Around { least: right, follow: None, base: false, follow_times: false }
        } else {
            Around { least: right, follow: around.follow, base: false, follow_times: around.follow_times }
        }
    }

    /// Bare `And<P, Q>`, `Or<P, Q>`, `Iff<P, Q>`, `Pair<A, B>` (or with `::<...>`).
    fn connective(&self, id: ExprId) -> Option<(usize, &'static str, u8, u8, ExprId, ExprId, ExprId)> {
        let Expr::Generic(f, args, _) = &self.ast[id].kind else { return None };
        let [a, b] = args.as_slice() else { return None };
        if a.kind.name.is_some() || b.kind.name.is_some() { return None }
        let Expr::Path(path) = &self.ast[*f].kind else { return None };
        let [name] = path.as_slice() else { return None };
        let word = self.ast[name.kind];
        if &self.source[name.span] != word { return None }
        let (slot, sign, left, right) = connective_spec(word)?;
        if self.shadowed[slot] || self.ast[id].span.start < self.declared_end[slot] {
            return None;
        }
        Some((slot, sign, left, right, *f, a.kind.value, b.kind.value))
    }

    /// Whether `id` is already `×` or will be rewritten to `×` (used for `&mut A × B`).
    fn is_times(&self, id: ExprId) -> bool {
        if let Some((slot, ..)) = self.connective(id) && slot == 3 && !self.opaque_tys.contains(&id) {
            return true;
        }
        matches!(self.infix_call(id), Some((_, _, true)))
    }

    /// Infix operator calls (`×`, `≈`, `++`, `∈`, `⊆`, `^`, `⋄`, etc.).
    fn infix_call(&self, id: ExprId) -> Option<(u8, u8, bool)> {
        let Expr::Call(f, args) = &self.ast[id].kind else { return None };
        let [a, _] = args.as_slice() else { return None };
        if self.ast[a.kind.value].span.end > self.ast[*f].span.start { return None }
        let Expr::Path(p) = &self.ast[*f].kind else { return None };
        let [op] = p.as_slice() else { return None };
        let text = self.ast[op.kind];
        if &self.source[self.ast[*f].span] == "⋄" {
            return Some((10, 11, false));
        }
        match text {
            "Index" | "RecordUpdate" => None,
            "|-" => Some((1, 1, false)),
            ".." => Some((4, 5, false)),
            "Same" | "∈" | "∉" | "⊆" | "#" => Some((5, 6, false)),
            "|" => Some((6, 7, false)),
            "⊕" => Some((7, 8, false)),
            "&" => Some((8, 9, false)),
            "<<" | ">>" => Some((9, 10, false)),
            "∪" => Some((10, 11, false)),
            "Concat" => Some((11, 10, false)),
            "×" => Some((11, 11, true)),
            "∙" | "⊓" | "⊔" | "∩" | "∖" => Some((11, 12, false)),
            "^" => Some((12, 12, false)),
            _ => None,
        }
    }

    /// Open-ended `∀ x: A, P`, `∃ x: A, P`, or `(x: A) → P` (not `Pi(...)`/`Exists(...)`).
    fn open_binder(&self, id: ExprId) -> Option<(&'a [Node<Param>], ExprId)> {
        if self.each.contains(&id) { return None }
        let Expr::Call(f, args) = &self.ast[id].kind else { return None };
        let [arg] = args.as_slice() else { return None };
        if arg.kind.name.is_some() { return None }
        let Expr::Lambda(ps, body) = &self.ast[arg.kind.value].kind else { return None };
        let head = match &self.ast[*f].kind {
            Expr::Generic(h, types, false) if types.len() == 1 && types[0].kind.name.is_none() => *h,
            _ => *f,
        };
        let Expr::Path(p) = &self.ast[head].kind else { return None };
        let [name] = p.as_slice() else { return None };
        if !matches!(self.ast[name.kind], "Pi" | "Exists") { return None }
        let (open, close) = (self.first(id), self.last(id));
        if matches!(self.text(open), "Pi" | "Exists") && self.kind(close) == Kind::RParen {
            return None;
        }
        Some((ps, *body))
    }

    fn prefix_call(&self, id: ExprId, f: ExprId) -> Option<u8> {
        let at = self.first(id);
        if self.last(f) != at || self.last(id) <= at { return None }
        if self.kind(at) == Kind::Not { return Some(5) }
        match self.text(at) {
            "&" | "↑" | "~" | "<-" => Some(13),
            "move" | "copy" if self.kind(at + 1) != Kind::LParen => Some(13),
            _ => None,
        }
    }

    /// In `f(a = b ∧ c)`, `a =` would be parsed as a named argument. Wrap if an edit
    /// exposed a bare `Ident =` / `Ident :=` at the start of a positional call argument.
    fn guard_named_arg(&mut self, arg_id: ExprId) {
        let (start, end) = (self.first(arg_id), self.last(arg_id));
        if !(start..=end).any(|i| self.edits.contains_key(&i)) { return }
        let mut emitted = (start..=end).filter(|&i| {
            self.edits.get(&i).is_none_or(|e| {
                !e.before.is_empty() || !e.after.is_empty() || e.text.is_none_or(|t| !t.is_empty())
            })
        });
        let Some(first) = emitted.next() else { return };
        if self.edits.get(&first).is_some_and(|e| !e.before.is_empty() || e.text.is_some() || !e.after.is_empty()) {
            return;
        }
        if self.kind(first) != Kind::Ident { return }
        let Some(second) = emitted.next() else { return };
        if self.edits.get(&second).is_some_and(|e| !e.before.is_empty() || e.text.is_some()) {
            return;
        }
        if matches!(self.kind(second), Kind::Assign | Kind::Define) {
            self.edits.entry(start).or_default().before.insert(0, '(');
            self.edits.entry(end).or_default().after.push(')');
        }
    }

    fn params(&mut self, params: &'a [Node<Param>]) {
        for p in params {
            self.expr(p.kind.ty, FREE);
            if let Some(&default) = self.defaults.get(&p.kind.ty) {
                self.expr(default, FREE);
            }
        }
    }

    fn decl(&mut self, id: DeclId) {
        if let Some(extra) = self.decl_extra.get(&id).cloned() {
            for e in extra { self.expr(e, FREE); }
        }
        if let Some(params) = self.sections.get(&id).copied() {
            self.params(params);
        }
        match &self.ast[id].kind.item {
            Item::Mutual(ids) => for &d in ids { self.decl(d); },
            Item::Namespace(name, ids) => {
                let saved = self.shadowed;
                if self.ast[name.kind] != "section" {
                    let mut next = saved;
                    self.collect_shadows(ids, &mut next);
                    self.shadowed = next;
                }
                for &d in ids { self.decl(d); }
                self.shadowed = saved;
            }
            Item::Fn(h, ty, body) | Item::Theorem(h, ty, body) => {
                self.params(&h.params);
                self.expr(*ty, FREE);
                self.expr(*body, FREE);
            }
            Item::Axiom(h, ty) => {
                self.params(&h.params);
                self.expr(*ty, FREE);
            }
            Item::Inductive(h, sort, ctors) => {
                self.params(&h.params);
                if let Some(s) = sort { self.expr(*s, FREE); }
                for c in ctors {
                    self.params(&c.kind.params);
                    if let Some(r) = c.kind.result { self.expr(r, FREE); }
                }
            }
            Item::Struct(h, sort, fields) | Item::Coinductive(h, sort, fields) => {
                self.params(&h.params);
                if let Some(s) = sort { self.expr(*s, FREE); }
                for f in fields {
                    if let Some(&(ps, ty)) = self.methods.get(&f.kind.name.span.start) {
                        self.params(ps);
                        self.expr(ty, FREE);
                    } else if self.signatures.contains(&f.kind.name.span.start) {
                        if let Expr::Call(_, args) = &self.ast[f.kind.value].kind
                            && let Expr::Lambda(ps, body) = &self.ast[args[0].kind.value].kind
                        {
                            self.params(ps);
                            self.expr(*body, FREE);
                        }
                    } else {
                        self.expr(f.kind.value, FREE);
                    }
                    if let Some(&default) = self.defaults.get(&f.kind.value) {
                        self.expr(default, FREE);
                    }
                }
            }
            Item::Import(_) | Item::Register(..) | Item::LinkedDesignation(..) => {}
        }
    }

    fn stmt(&mut self, id: StmtId) {
        if let Some(extra) = self.stmt_extra.get(&id).cloned() {
            for e in extra { self.expr(e, FREE); }
        }
        match self.ast[id].kind {
            Stmt::Bind { ty, value, .. } => {
                if let Some(t) = ty { self.expr(t, FREE); }
                self.expr(value, FREE);
            }
            Stmt::Assign(a, b) | Stmt::While(a, b) => {
                self.expr(a, FREE);
                self.expr(b, FREE);
            }
            Stmt::Return(x) => if let Some(x) = x { self.expr(x, FREE); },
            Stmt::For { iter, body, .. } => {
                self.expr(iter, FREE);
                self.expr(body, FREE);
            }
            Stmt::Eval(x) => self.expr(x, FREE),
        }
    }

    fn expr(&mut self, id: ExprId, around: Around) {
        use Expr::*;
        if !self.seen.insert(id) || self.ast[id].span.start == self.ast[id].span.end {
            return;
        }
        if self.goals.contains(&id) || self.signs.contains(&id) {
            return;
        }
        if let Some(&value) = self.actions.get(&id) {
            let after = self.place_prefix(id, 13, around);
            self.expr(value, after);
            return;
        }
        if self.run_first.contains(&id) || self.binding_match.contains(&id) {
            if let Call(_, args) = &self.ast[id].kind && args.len() >= 2 {
                self.expr(args[0].kind.value, FREE);
                if let Lambda(_, body) = self.ast[args[1].kind.value].kind {
                    self.expr(body, around);
                }
            }
            return;
        }
        if !around.base && !self.opaque_tys.contains(&id)
            && let Some((slot, sign, left, right, f, a, b)) = self.connective(id)
            && self.ast[a].span.start < self.ast[a].span.end
            && self.ast[b].span.start < self.ast[b].span.end
        {
            let (start, end) = (self.first(id), self.last(id));
            let (fa, la, fb, lb) = (self.first(a), self.last(a), self.first(b), self.last(b));
            let head_ok = self.first(f) == start && fa > start && self.kind(fa - 1) == Kind::Lt
                && (fa - 1 == start + 1 || fa - 1 == start + 2 && self.kind(start + 1) == Kind::Scope);
            let mid_ok = la + 2 == fb && self.kind(la + 1) == Kind::Comma;
            let tail_ok = lb < end && self.kind(end) == Kind::Gt
                && (lb + 1 == end || lb + 2 == end && self.kind(lb + 1) == Kind::Comma);
            if head_ok && mid_ok && tail_ok {
                self.changed = true;
                let (left_around, right_around) = self.place_binary(id, left, right, slot == 3, around);
                self.drop_tokens(start..=fa - 1);
                self.put(la + 1, sign);
                self.drop_tokens(lb + 1..=end);
                self.expr(a, left_around);
                self.expr(b, right_around);
                return;
            }
        }
        if self.each.contains(&id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            let Lambda(_, inner) = &self.ast[args[0].kind.value].kind else { unreachable!() };
            let family = match &self.ast[*inner].kind {
                Within(f) => *f,
                Call(_, args) => args[0].kind.value,
                _ => unreachable!(),
            };
            let Lambda(test, body) = &self.ast[family].kind else { unreachable!() };
            let after = self.place_prefix(id, 0, around);
            if let Binary(_, _, bound) = &self.ast[test[0].kind.ty].kind {
                self.expr(*bound, FREE);
            } else if let Call(_, args) = &self.ast[test[0].kind.ty].kind {
                self.expr(args[1].kind.value, FREE);
            }
            self.expr(*body, Around { least: 0, ..after });
            return;
        }
        if self.ranges.contains(&id) {
            let Call(f, args) = &self.ast[id].kind else { unreachable!() };
            let after = self.place_prefix(id, 6, around);
            if let Project(from, _) = self.ast[*f].kind { self.expr(from, FREE); }
            if let Some((body, bounds)) = args.split_last() {
                for a in bounds { self.expr(a.kind.value, FREE); }
                if let Lambda(_, body) = self.ast[body.kind.value].kind {
                    self.expr(body, after);
                }
            }
            return;
        }
        if self.not_in.contains(&id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            let Call(_, ends) = &self.ast[args[0].kind.value].kind else { unreachable!() };
            let (la, ra) = self.place_binary(id, 5, 6, false, around);
            self.expr(ends[0].kind.value, la);
            self.expr(ends[1].kind.value, ra);
            return;
        }
        if self.borrow_mut.contains(&id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            let inner = args[0].kind.value;
            let least = if self.is_times(inner) { 11 } else { 13 };
            let child_around = if around.base || around.follow_times || around.follow.is_some_and(|f| f >= 13) {
                self.wrap(id);
                Around { least, follow: None, base: false, follow_times: false }
            } else {
                Around { least, follow: around.follow, base: false, follow_times: around.follow_times }
            };
            self.expr(inner, child_around);
            return;
        }
        if self.arg_mode.contains(&id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            let after = self.place_prefix(id, 13, around);
            self.expr(args[0].kind.value, after);
            return;
        }
        if self.views.contains(&id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            let after = self.place_prefix(id, 0, around);
            self.expr(args[0].kind.value, FREE);
            self.expr(args[1].kind.value, Around { least: 0, ..after });
            return;
        }
        if let Some(&open_left) = self.open_range.get(&id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            if open_left {
                let after = self.place_prefix(id, 0, around);
                self.expr(args[0].kind.value, Around { least: 0, ..after });
            } else {
                self.expr(args[0].kind.value, Around { base: true, ..FREE });
            }
            return;
        }
        if let Some(&ty) = self.within_for.get(&id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            self.expr(args[0].kind.value, FREE);
            self.expr(ty, FREE);
            self.expr(args[1].kind.value, FREE);
            return;
        }
        if let Some((ps, body)) = self.open_binder(id) {
            let after = self.place_prefix(id, 0, around);
            self.params(ps);
            self.expr(body, Around { least: 0, ..after });
            return;
        }
        if let Some((left, right, is_times)) = self.infix_call(id) {
            let Call(_, args) = &self.ast[id].kind else { unreachable!() };
            let (la, ra) = self.place_binary(id, left, right, is_times, around);
            self.expr(args[0].kind.value, la);
            self.expr(args[1].kind.value, ra);
            return;
        }
        match &self.ast[id].kind {
            Path(_) | Nat(_) | Str(_) | Hole(_) | InferredSort | Ranged(_) | Within(_) | Known(_) => {}
            Format(parts, _) => for &(_, e) in parts { self.expr(e, FREE); },
            Sort(x) => if let Some(x) = x { self.expr(*x, FREE); },
            Group(x) if self.decreasing.contains(&id) => {
                self.expr(*x, Around { base: true, ..FREE });
            }
            Group(x) => self.expr(*x, FREE),
            Tuple(xs) => match self.named_tuples.get(&id).copied() {
                Some(params) => self.params(params),
                None => for &x in xs { self.expr(x, FREE); },
            },
            Lambda(ps, body) => {
                let after = self.place_prefix(id, 0, around);
                self.params(ps);
                self.expr(*body, Around { least: 0, ..after });
            }
            Unary(crate::Unary::Explicit, x) => self.expr(*x, Around { base: true, ..FREE }),
            Unary(op, x) => {
                let right = if *op == crate::Unary::Neg { 12 } else { 13 };
                let after = self.place_prefix(id, right, around);
                self.expr(*x, after);
            }
            Binary(op, a, b) => {
                let (left, right) = power(*op);
                let (la, ra) = self.place_binary(id, left, right, false, around);
                self.expr(*a, la);
                self.expr(*b, ra);
            }
            Generic(f, args, _) => {
                self.expr(*f, Around { base: true, ..FREE });
                for a in args { self.expr(a.kind.value, FREE); }
            }
            Call(f, args) if let [x] = args.as_slice() && let Some(right) = self.prefix_call(id, *f) => {
                let after = self.place_prefix(id, right, around);
                self.expr(x.kind.value, after);
            }
            Call(f, args) => {
                let ordinary = self.first(*f) == self.first(id)
                    && self.last(*f) + 1 < self.ast.tokens.len()
                    && self.kind(self.last(*f) + 1) == Kind::LParen
                    && self.kind(self.last(id)) == Kind::RParen;
                self.expr(*f, Around { base: true, ..FREE });
                for (i, a) in args.iter().enumerate() {
                    let base = i == 0 && self.ast[a.kind.value].span.end <= self.ast[*f].span.start;
                    self.expr(a.kind.value, Around { base, ..FREE });
                    if ordinary && a.kind.name.is_none() {
                        self.guard_named_arg(a.kind.value);
                    }
                }
            }
            Universes(x, levels) => {
                self.expr(*x, Around { base: true, ..FREE });
                for &l in levels { self.expr(l, FREE); }
            }
            Project(x, _) | Try(x) => self.expr(*x, Around { base: true, ..FREE }),
            If { cond, yes, no, .. } => {
                self.expr(*cond, FREE);
                self.expr(*yes, FREE);
                self.expr(*no, FREE);
            }
            Match(x, _, motive, arms) => {
                self.expr(*x, FREE);
                if let Some(m) = motive { self.expr(*m, FREE); }
                for a in arms { self.expr(a.kind.body, FREE); }
            }
            Corec { init, fields, .. } => {
                self.expr(*init, FREE);
                for f in fields { self.expr(f.kind.value, FREE); }
            }
            Block(stmts, tail) => {
                for &s in stmts { self.stmt(s); }
                if let Some(t) = tail { self.expr(*t, FREE); }
                if let Some(fs) = self.fills.get(&id).cloned() {
                    for (ty, value) in fs {
                        if let Some(t) = ty { self.expr(t, FREE); }
                        self.expr(value, FREE);
                    }
                }
            }
            By(x) => self.expr(*x, Around { base: true, ..FREE }),
        }
    }

    fn finish(&self) -> String {
        let mut out = String::with_capacity(self.source.len());
        let mut end = 0;
        for (i, t) in self.ast.tokens.iter().enumerate() {
            out.push_str(&self.source[end..t.span.start as usize]);
            if let Some(e) = self.edits.get(&i) {
                out.push_str(&e.before);
                out.push_str(e.text.unwrap_or(&self.source[t.span]));
                out.push_str(&e.after);
            } else {
                out.push_str(&self.source[t.span]);
            }
            end = t.span.end as usize;
        }
        out.push_str(&self.source[end..]);
        out
    }
}
