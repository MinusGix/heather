//! `rule theorem T(…): l == r { … }` is the theorem `T`, and after it
//!
//! ```text
//! fn T::sides → List<Sides> { by rule(@T) }
//! theorem T::right: AllRight(T::sides) { by rule(@T) }
//! fn T::rules → Rules() { rules_with(T::sides, T::right) }
//! register rule T::rules;
//! ```
//!
//! `register rule P;` expands in the same way, with `fn P::rules → Rules() { by rule(@P, P::sides, P::right) }`,
//! so `P` can be either an existing theorem (e.g. `BitVec::add_zero`) or a hand-built `Rules` list.
//!
//! with the names of `native::optimize::pieces`, so the compiler can use `T` wherever it is
//! in scope. The proof is a theorem, since whoever imports a theorem doesn't load its proof.
//! docs/native/compiler-design.md, section 9, says what it is for.
use crate::*;

/// The type of what a rule says. A file that doesn't import the compiler's rules lacks this first.
pub const SIDES: &str = "native::optimize::pieces::Native::Optimize::Sides";

impl Ast<'_> {
    pub fn has_rules(&self) -> bool {
        !self.rules_added && (self.syntax.iter().any(|s| self.is_rule(s))
            || self.decls.iter().any(|d| self.is_register_rule(&d.kind.item)))
    }

    fn is_rule(&self, s: &Surface) -> bool { matches!(s, Surface::Modifier(_, name) if self[name.kind] == "rule") }

    fn is_register_rule(&self, item: &Item) -> bool {
        matches!(item, Item::Register(table, _) if self[table.kind] == "rule")
    }

    /// Write out what the rules declare. The formatter works on the tree before this.
    pub fn add_rules(&mut self) {
        if self.rules_added { return }
        self.rules_added = true;
        let marked: Vec<_> = self.syntax.iter().filter(|s| self.is_rule(s)).map(|s| match s { Surface::Modifier(id, _) => *id, _ => unreachable!() }).collect();
        let registered = self.decls.iter().any(|d| self.is_register_rule(&d.kind.item));
        if marked.is_empty() && !registered { return }
        self.syntax.retain(|s| !matches!(s, Surface::Modifier(id, _) if marked.contains(id)));
        let roots = std::mem::take(&mut self.roots);
        self.roots = self.with_rules(roots, &marked);
    }

    fn with_rules(&mut self, ids: Vec<DeclId>, marked: &[DeclId]) -> Vec<DeclId> {
        let mut out = Vec::with_capacity(ids.len());
        for id in ids {
            match &self.decls[id.0 as usize].kind.item {
                Item::Namespace(..) => {
                    out.push(id);
                    let Item::Namespace(_, children) = &mut self.decls[id.0 as usize].kind.item else { unreachable!() };
                    let children = std::mem::take(children);
                    let all = self.with_rules(children, marked);
                    let Item::Namespace(_, children) = &mut self.decls[id.0 as usize].kind.item else { unreachable!() };
                    *children = all;
                }
                &Item::Theorem(Header { name, .. }, ..) if marked.contains(&id) => {
                    out.push(id);
                    let mut path = self.syntax.iter().find_map(|s| match s {
                        Surface::Qualifier(n, path) if *n == name => Some(path.clone()),
                        _ => None,
                    }).unwrap_or_default();
                    path.push(name);
                    out.extend(self.rule(path, name.span, name.span, false, None));
                }
                Item::Register(table, target) if self[table.kind] == "rule" => {
                    let target = target.clone();
                    let decl_span = self.decls[id.0 as usize].span;
                    let target_span = Span { start: target[0].span.start, end: target.last().unwrap().span.end };
                    let priv_mod = self.syntax.iter().find_map(|s| match s {
                        Surface::Modifier(d, word) if *d == id && self[word.kind] == "priv" => Some(*word),
                        _ => None,
                    });
                    out.extend(self.rule(target, decl_span, target_span, true, priv_mod));
                }
                _ => out.push(id),
            }
        }
        out
    }

    fn rule(&mut self, path: Vec<Name>, span: Span, target_span: Span, from_register: bool, priv_mod: Option<Name>) -> [DeclId; 4] {
        let made = ["sides", "right", "rules"].map(|name| {
            let name = self.named(name, span);
            self.syntax.push(Surface::Qualifier(name, path.clone()));
            let own = path.iter().copied().chain([name]).collect::<Vec<_>>();
            (Header { name, universes: vec![], params: vec![] }, own)
        });
        let [sides, right] = [0, 1].map(|i| made[i].1.clone());
        let [(sides_head, _), (right_head, _), (rules_head, rules)] = made;
        let explicit_target = |me: &mut Self| {
            let value = me.expr(target_span, Expr::Path(path.clone()));
            me.expr(target_span, Expr::Unary(Unary::Explicit, value))
        };
        let read = [(); 2].map(|_| {
            let value = explicit_target(self);
            let tactic = vec![self.named("rule", target_span)];
            let call = self.call(tactic, &[value], target_span);
            self.expr(target_span, Expr::By(call))
        });
        let list = vec![self.named("List", span)];
        let (sides_ty, all_right, rules_ty, with) = (self.piece("Sides", span), self.piece("AllRight", span), self.piece("Rules", span), self.piece("rules_with", span));
        let sides_ty = self.expr(span, Expr::Path(sides_ty));
        let sides_ty = self.call(list, &[sides_ty], span);
        let [said, said_too, proved] = [sides.clone(), sides, right].map(|path| self.expr(span, Expr::Path(path)));
        let right_ty = self.call(all_right, &[said], span);
        let rules_ty = self.call(rules_ty, &[], span);
        let whole = if from_register {
            let value = explicit_target(self);
            let tactic = vec![self.named("rule", target_span)];
            let call = self.call(tactic, &[value, said_too, proved], target_span);
            self.expr(target_span, Expr::By(call))
        } else {
            self.call(with, &[said_too, proved], span)
        };
        let table = self.named("rule", span);
        let decls = [
            Item::Fn(sides_head, sides_ty, read[0]),
            Item::Theorem(right_head, right_ty, read[1]),
            Item::Fn(rules_head, rules_ty, whole),
            Item::Register(table, rules),
        ].map(|item| {
            self.decls.push(Node { span, kind: Decl { public: false, instance: false, item } });
            DeclId(self.decls.len() as u32 - 1)
        });
        if let Some(word) = priv_mod {
            for id in decls {
                self.syntax.push(Surface::Modifier(id, word));
            }
        }
        decls
    }

    /// A name of the module that defines rules.
    fn piece(&mut self, name: &'static str, span: Span) -> Vec<Name> {
        let home = SIDES.rsplit_once("::").unwrap().0;
        home.split("::").chain([name]).map(|part| self.named(part, span)).collect()
    }

    fn call(&mut self, function: Vec<Name>, args: &[ExprId], span: Span) -> ExprId {
        let function = self.expr(span, Expr::Path(function));
        self.expr(span, Expr::Call(function, args.iter().map(|&value| Node { span, kind: Arg { name: None, value } }).collect()))
    }

    fn named(&mut self, text: &'static str, span: Span) -> Name {
        let kind = self.symbols.iter().position(|s| *s == text).unwrap_or_else(|| { self.symbols.push(text); self.symbols.len() - 1 });
        Node { span, kind: SymId(kind as u32) }
    }

    fn expr(&mut self, span: Span, kind: Expr) -> ExprId {
        self.exprs.push(Node { span, kind });
        ExprId(self.exprs.len() as u32 - 1)
    }
}
