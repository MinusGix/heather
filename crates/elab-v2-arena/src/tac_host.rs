//! Invocation-local tactic effects. Quotations are solved K1 expressions,
//! with de Bruijn locals and explicit universe arguments.
use heather_k1::hash::HashMap;
use super::{GAS, Module, k, tactics::bind};
use k::{Expr, Node};

/// Up to 64 snapshot, inference or quotation requests per invocation.
/// Each kernel request has its own fuel bound. Rollback never refunds fuel.
pub struct TacHost<'a> {
    pub(super) module: &'a Module,
    pub(super) inputs: &'a [Expr],
    pub(super) goal: Expr,
    pub(super) domains: Vec<Expr>,
    pub(super) levels: u16,
    pub(super) trail: Vec<(u32, Expr)>,
    pub(super) checked: Option<Expr>,
    pub(super) remaining: Option<usize>,
}

pub struct Mark(usize);

impl TacHost<'_> {
    pub fn goal(&self) -> &Expr { &self.goal }
    pub fn domains(&self) -> &[Expr] { &self.domains }
    pub fn global(&self, name: &str) -> Option<u32> { self.module.lookup(name) }

    // Producer-owned numbered holes never alias elaborator metavariables.
    // Assignments are single-write until restored.
    pub fn mark(&self) -> Mark { Mark(self.trail.len()) }
    pub fn restore(&mut self, mark: Mark) { self.trail.truncate(mark.0) }
    pub fn get(&self, hole: u32) -> Option<&Expr> {
        self.trail.iter().find(|p| p.0 == hole).map(|p| &p.1)
    }
    pub fn assign(&mut self, hole: u32, term: Expr) -> bool {
        if self.trail.len() >= 256 || self.get(hole).is_some() { return false }
        self.trail.push((hole, term));
        true
    }

    pub(super) fn request(&mut self) -> k::Result<&dyn heather_k1_tactics::KernelEnv> {
        self.remaining = self.remaining.and_then(|n| n.checked_sub(1));
        self.remaining.ok_or(k::Error::Fuel)?;
        Ok(self.module)
    }

    // A callback may catch an error and submit a different proof. Resource
    // exhaustion ends the invocation even if the callback ignores it.
    fn metered<T>(&mut self, result: k::Result<T>) -> k::Result<T> {
        if matches!(result, Err(k::Error::Fuel)) { self.remaining = None; }
        result
    }

    pub fn infer(&mut self, term: Expr) -> k::Result<Expr> {
        let closed = bind(&self.domains, term, true);
        let levels = self.levels;
        let result = self.request()?.infer(levels, &closed, GAS);
        let mut ty = self.metered(result)?;
        for _ in &self.domains {
            let Node::Pi(_, body) = &*ty else { return Err(k::Error::Expected("function type")) };
            ty = body.clone();
        }
        Ok(ty)
    }

    /// Check without publication. Neither the target nor its telescope
    /// can be substituted by the producer.
    pub fn quote(&mut self, term: Expr) -> k::Result<Expr> {
        self.request()?;
        self.metered(self.check(term))
    }

    pub(super) fn check(&self, term: Expr) -> k::Result<Expr> {
        use heather_k1_tactics::KernelEnv;
        let decl = k::Decl::Def { univ_params: self.levels, reducible: false,
            ty: bind(&self.domains, self.goal.clone(), false),
            body: bind(&self.domains, term.clone(), true) };
        self.module.check_decl(&decl, GAS)?;
        Ok(term)
    }

    /// Share IDs across the goal, domain types and checked arguments. Cuts
    /// represent unread edges and must never be treated as equal terms.
    pub fn snapshot(&mut self, depth: usize, budget: usize) -> k::Result<Snapshot> {
        self.request()?;
        let mut s = Snapshot { goal: Id::Cut, locals: vec![], args: vec![], nodes: vec![] };
        let mut memo = HashMap::default();
        let mut left = budget.min(4096);
        let mut next = self.domains.len();
        let mut root = |term: &Expr, scope| s.visit(term, scope, depth.min(64), &mut left, &mut next, &mut memo);
        let goal = root(&self.goal, self.domains.len());
        let locals = self.domains.iter().enumerate().map(|(i, t)| root(t, i)).collect();
        let args = self.inputs.iter().map(|t| root(t, self.domains.len())).collect();
        Ok(Snapshot { goal, locals, args, ..s })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Id { Cut, Node(usize) }
pub struct View { pub term: Expr, pub scope: usize, pub children: Vec<Id> }
pub struct Spine { pub head: Id, pub args: Vec<Id> }
pub struct Snapshot {
    pub goal: Id,
    /// Domain roots, outermost first, each in the preceding scope.
    pub locals: Vec<Id>,
    pub args: Vec<Id>,
    nodes: Vec<View>,
}

impl Snapshot {
    pub fn view(&self, id: Id) -> Option<&View> {
        match id { Id::Cut => None, Id::Node(i) => self.nodes.get(i) }
    }
    pub fn spine(&self, mut head: Id) -> Spine {
        let mut args = vec![];
        while let Some(v) = self.view(head) && matches!(*v.term, Node::App(..)) {
            args.push(v.children[1]);
            head = v.children[0];
        }
        args.reverse();
        Spine { head, args }
    }

    fn visit(&mut self, t: &Expr, scope: usize, depth: usize, left: &mut usize,
        next: &mut usize, memo: &mut HashMap<(usize, Expr), Id>) -> Id
    {
        if depth == 0 { return Id::Cut }
        let key = (scope, t.clone());
        if let Some(id) = memo.get(&key) { return *id }
        if *left == 0 { return Id::Cut }
        *left -= 1;
        let mut children = vec![];
        t.map(self, |s, child, binds| {
            let local = if binds == 0 { scope } else { *next += 1; *next };
            children.push(s.visit(child, local, depth - 1, left, next, memo));
            Ok(child.clone())
        }, |_, l| Ok(l.clone())).expect("infallible traversal");
        let id = Id::Node(self.nodes.len());
        self.nodes.push(View { term: t.clone(), scope, children });
        memo.insert(key, id);
        id
    }
}
