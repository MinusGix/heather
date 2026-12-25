//! With which types a program calls its generic functions.
//!
//! `heather build` makes some functions routines of their own. For a generic one that is one routine for
//! each list of types that it is called with, such as `twice<Output>`. The source of a call doesn't say
//! them, and the elaborated term does.
use super::*;
use heather_k1::{Expr, Fuel, Node};
use std::collections::BTreeSet;

/// What a term is made of.
fn continue_with(x: &Expr, open: &mut Vec<Expr>) { let _ = x.map(open, |open, y, _| { open.push(y.clone()); Ok(y.clone()) }, |_, l| Ok(l.clone())); }

impl Module {
    /// The generic functions that the functions in `f` call, with their types as one writes them. For one that takes a function,
    /// it says how a routine for this call is written ([Self::with_functions]).
    /// Only functions in modules of which `program` says so are looked into.
    pub fn given_types(&self, f: &Expr, program: &dyn Fn(&str) -> bool) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let (mut open, mut seen, mut opened) = (vec![f.clone()], heather_k1::hash::HashSet::default(), heather_k1::hash::HashSet::default());
        while let Some(x) = open.pop() {
            if !seen.insert(x.clone()) { continue }
            let (head, args) = x.spine();
            // One of the library is only looked into if it is given a function.
            if let Node::Const(id, levels) = &**head {
                let own = self.origin(*id).is_none_or(program);
                // What it is given before its first value. Inside of a function that is taken apart
                // here all types are known.
                let kinds = self.leading(*id);
                let given = kinds.iter().zip(&args).take_while(|(_, x)| x.loose_bvars() == 0).count();
                if given == kinds.len() && let Some(&Some(body)) = self.definitions.get(*id as usize) {
                    let call = Node::Const(*id, levels.clone()).expr().apps(args[..given].iter().cloned());
                    let functions = self.functions_in(*id, levels, &args[..given], &args[given..]);
                    if !functions.is_empty() {
                        out.extend(self.with_functions(*id, &call, levels, &args[..given], &args[given..]));
                        // What it calls with them can be told then, too. So it is opened for these.
                        if opened.insert(call.apps(functions)) && let Ok(body) = self.given_body(body, levels, &args) { open.push(body); }
                    } else if own {
                        if given > 0 && let Some(call) = self.in_source(&call) { out.insert(call); }
                        if opened.insert(call) && let Ok(body) = self.given_body(body, levels, &args[..given]) { open.push(body); }
                    }
                }
            }
            continue_with(&x, &mut open);
        }
        out
    }

    /// Which functions with a name a call has among its arguments.
    fn functions_in(&self, id: u32, levels: &[heather_k1::LevelExpr], types: &[Expr], values: &[Expr]) -> Vec<Expr> {
        let mut found = vec![];
        let Some(mut ty) = self.type_given(id, levels, types) else { return found };
        for x in values {
            let Node::Pi(a, b) = &*ty.clone() else { break };
            if matches!(&**a, Node::Pi(..)) && matches!(&**x.spine().0, Node::Const(..)) { found.push(x.clone()); }
            ty = b.clone();
        }
        found
    }

    /// A call of a function that takes functions, such as `each_file(b"cat", copy_file, …)`, as [Self::given_types] gives it. In four
    /// parts with `|` between them: the function with its types, the parameters that are left, the result, and all arguments,
    ///
    /// ```text
    /// each_file<…>|a0: Text, a2: Disk, …|Bool|a0, copy_file<…>, a2, …
    /// ```
    ///
    /// So a routine can be written for that call. A function among the arguments has to be one with a name, `copy_file` or
    /// `search(word)`. What it has of its own then is a parameter, too.
    fn with_functions(&self, id: u32, call: &Expr, levels: &[heather_k1::LevelExpr], types: &[Expr], values: &[Expr]) -> Option<String> {
        let (mut params, mut inputs, mut functions) = (vec![], vec![], 0);
        let mut ty = self.type_given(id, levels, types)?;
        for (i, x) in values.iter().enumerate() {
            let Node::Pi(a, b) = &*ty.clone() else { return None };
            // Nothing after it may speak of this argument.
            if a.loose_bvars() != 0 { return None }
            if let Node::Pi(..) = &**a {
                let (g, args) = x.spine();
                let Node::Const(g_id, g_levels) = &**g else { return None };
                let (types, own) = args.split_at(self.leading(*g_id).len().min(args.len()));
                if types.iter().any(|x| x.loose_bvars() != 0) { return None }
                let mut of = self.type_given(*g_id, g_levels, types)?;
                let mut names = vec![];
                for j in 0..own.len() {
                    let Node::Pi(a, b) = &*of.clone() else { return None };
                    if a.loose_bvars() != 0 { return None }
                    names.push(format!("a{i}_{j}"));
                    params.push(format!("a{i}_{j}: {}", self.in_source(a)?));
                    of = b.clone();
                }
                let g = self.in_source(&g.clone().apps(types.iter().cloned()))?;
                inputs.push(if names.is_empty() { g } else { format!("{g}({})", names.join(", ")) });
                functions += 1;
            } else {
                params.push(format!("a{i}: {}", self.in_source(a)?));
                inputs.push(format!("a{i}"));
            }
            ty = b.clone();
        }
        if functions == 0 || matches!(&*ty, Node::Pi(..)) || ty.loose_bvars() != 0 { return None }
        Some([self.in_source(call)?, params.join(", "), self.in_source(&ty)?, inputs.join(", ")].join("|"))
    }

    /// The type of a function for these types and instances.
    fn type_given(&self, id: u32, levels: &[heather_k1::LevelExpr], types: &[Expr]) -> Option<Expr> {
        let db = self.db.borrow();
        let ty = db.decl_type(id).ok().and_then(|ty| db.export(ty).ok())?;
        let mut fuel = Fuel::new(10_000_000);
        let mut ty = fuel.levels(&ty, levels).ok()?;
        for x in types {
            let Node::Pi(_, b) = &*ty.clone() else { return None };
            ty = fuel.sub(b, x).ok()?;
        }
        Some(ty)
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
