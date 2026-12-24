//! `rule theorem T(…): l == r { … }` is the theorem `T`, and after it
//!
//! ```text
//! fn T::rules → native::optimize::pieces::Native::Optimize::Rules() { by rule(@T) }
//! register rule T::rules;
//! ```
//!
//! so the compiler can use `T` wherever it is in scope. docs/native/compiler-design.md,
//! section 9, says what for.
use crate::*;

/// The type of what a rule declares.
pub const RULES: &str = "native::optimize::pieces::Native::Optimize::Rules";

impl Ast<'_> {
    pub fn has_rules(&self) -> bool { self.syntax.iter().any(|s| self.is_rule(s)) }

    fn is_rule(&self, s: &Surface) -> bool { matches!(s, Surface::Modifier(_, name) if self[name.kind] == "rule") }

    /// Write out what the rules declare. The formatter works on the tree before this.
    pub fn add_rules(&mut self) {
        let marked: Vec<_> = self.syntax.iter().filter(|s| self.is_rule(s)).map(|s| match s { Surface::Modifier(id, _) => *id, _ => unreachable!() }).collect();
        if marked.is_empty() { return }
        self.syntax.retain(|s| !matches!(s, Surface::Modifier(id, _) if marked.contains(id)));
        let roots = std::mem::take(&mut self.roots);
        self.roots = self.with_rules(roots, &marked);
    }

    fn with_rules(&mut self, ids: Vec<DeclId>, marked: &[DeclId]) -> Vec<DeclId> {
        let mut out = Vec::with_capacity(ids.len());
        for id in ids {
            out.push(id);
            match &mut self.decls[id.0 as usize].kind.item {
                Item::Namespace(_, children) => {
                    let children = std::mem::take(children);
                    let all = self.with_rules(children, marked);
                    let Item::Namespace(_, children) = &mut self.decls[id.0 as usize].kind.item else { unreachable!() };
                    *children = all;
                }
                &mut Item::Theorem(Header { name, .. }, ..) if marked.contains(&id) => out.extend(self.rule(name)),
                _ => {}
            }
        }
        out
    }

    fn rule(&mut self, theorem: Name) -> [DeclId; 2] {
        let span = theorem.span;
        let mut path = self.syntax.iter().find_map(|s| match s {
            Surface::Qualifier(n, path) if *n == theorem => Some(path.clone()),
            _ => None,
        }).unwrap_or_default();
        path.push(theorem);
        let name = self.named("rules", span);
        self.syntax.push(Surface::Qualifier(name, path.clone()));
        let ty = RULES.split("::").map(|part| self.named(part, span)).collect();
        let ty = self.expr(span, Expr::Path(ty));
        let ty = self.expr(span, Expr::Call(ty, vec![]));
        let tactic = vec![self.named("rule", span)];
        let (tactic, value) = (self.expr(span, Expr::Path(tactic)), self.expr(span, Expr::Path(path.clone())));
        let value = self.expr(span, Expr::Unary(Unary::Explicit, value));
        let call = self.expr(span, Expr::Call(tactic, vec![Node { span, kind: Arg { name: None, value } }]));
        let body = self.expr(span, Expr::By(call));
        path.push(name);
        let table = self.named("rule", span);
        [Item::Fn(Header { name, universes: vec![], params: vec![] }, ty, body), Item::Register(table, path)].map(|item| {
            self.decls.push(Node { span, kind: Decl { public: false, instance: false, item } });
            DeclId(self.decls.len() as u32 - 1)
        })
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
