//! With which types a program calls its generic functions.
//!
//! `heather build` makes some functions routines of their own. For a generic one that is one routine for
//! each list of types that it is called with, such as `twice<Output>`. The source of a call doesn't say
//! them, and the elaborated term does.
use super::*;
use heather_k1::{Expr, Fuel, Node};
use std::collections::BTreeSet;

impl Module {
    /// The generic functions that the functions in `f` call, with their types as one writes them.
    /// Only functions in modules of which `program` says so are looked into.
    pub fn given_types(&self, f: &Expr, program: &dyn Fn(&str) -> bool) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let (mut open, mut seen, mut opened) = (vec![f.clone()], heather_k1::hash::HashSet::default(), heather_k1::hash::HashSet::default());
        while let Some(x) = open.pop() {
            if !seen.insert(x.clone()) { continue }
            let (head, args) = x.spine();
            if let Node::Const(id, levels) = &**head && self.origin(*id).is_none_or(program) {
                // What it is given before its first value. Inside of a function that is taken apart
                // here all types are known.
                let kinds = self.leading(*id);
                let given = kinds.iter().zip(&args).take_while(|(_, x)| x.loose_bvars() == 0).count();
                if given == kinds.len() && let Some(&Some(body)) = self.definitions.get(*id as usize) {
                    let call = Node::Const(*id, levels.clone()).expr().apps(args[..given].iter().cloned());
                    if given > 0 && let Some(call) = self.in_source(&call) { out.insert(call); }
                    if opened.insert(call) && let Ok(body) = self.given_body(body, levels, &args[..given]) { open.push(body); }
                }
            }
            let _ = x.map(&mut open, |open, y, _| { open.push(y.clone()); Ok(y.clone()) }, |_, l| Ok(l.clone()));
        }
        out
    }

    fn given_body(&self, body: k1_arena::ExprId, levels: &[heather_k1::LevelExpr], args: &[Expr]) -> heather_k1::Result<Expr> {
        let mut fuel = Fuel::new(10_000_000);
        let mut f = fuel.levels(&self.db.borrow().export(body)?, levels)?;
        for x in args {
            let Node::Lam(_, b) = &*f else { return Ok(f) };
            f = fuel.sub(b, x)?;
        }
        Ok(f)
    }

    /// For the parameters before the first value: whether each is a type. The others are instances.
    fn leading(&self, id: u32) -> Vec<bool> {
        let db = self.db.borrow();
        let Some(mut ty) = db.decl_type(id).ok().and_then(|ty| db.export(ty).ok()) else { return vec![] };
        let mut out = vec![];
        while let Node::Pi(a, b) = &*ty.clone() {
            match &**a.spine().0 {
                Node::Sort(_) => out.push(true),
                Node::Const(c, _) if self.families.get(c).is_some_and(|f| f.class) => out.push(false),
                _ => break,
            }
            ty = b.clone();
        }
        out
    }

    fn in_full(&self, id: u32) -> String { format!("{}::{}", self.origin(id).unwrap_or_default(), self.global_name(id)) }

    /// A closed type, or a function with its types, as one could write it anywhere, if it is made of names and numbers.
    /// Instances are left out, since they are found.
    pub fn in_source(&self, x: &Expr) -> Option<String> {
        let (head, args) = x.spine();
        match &**head {
            Node::Const(id, _) => {
                let kinds = self.leading(*id);
                let (types, rest) = args.split_at(kinds.len().min(args.len()));
                let list = |xs: &mut dyn Iterator<Item = &Expr>, open, close| {
                    let xs = xs.map(|x| self.in_source(x)).collect::<Option<Vec<_>>>()?;
                    Some(if xs.is_empty() { String::new() } else { format!("{open}{}{close}", xs.join(", ")) })
                };
                let types = list(&mut types.iter().zip(kinds).filter(|x| x.1).map(|x| x.0), "<", ">")?;
                Some(format!("{}{types}{}", self.in_full(*id), list(&mut rest.iter(), "(", ")")?))
            }
            Node::NatLit(n) if args.is_empty() => Some(n.to_string()),
            _ => None,
        }
    }
}
