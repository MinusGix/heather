//! Import-scoped registry dependencies for the segment cache.
use heather_k1::hash::{HashMap, HashSet};
use super::registry::*;
use super::{Finished, Hash, Module, Segment, Slots, Symbol, digest, field, invalid, k, nominal, s, symbol};
use std::{collections::{BTreeMap, BTreeSet}, io::Result};

/// Built-in `Operator::*` class names paired with the `as ...` designation ops they can compete with.
const OPERATOR_CLASS_OPS: [(&str, &str); 13] = [
    ("as +", "Operator::Add"),
    ("as -", "Operator::Sub"),
    ("as *", "Operator::Mul"),
    ("as /", "Operator::Div"),
    ("as %", "Operator::Rem"),
    ("as <", "Operator::Order"),
    ("as <=", "Operator::Order"),
    ("as &", "Operator::Bits"),
    ("as |", "Operator::Bits"),
    ("as ⊕", "Operator::Bits"),
    ("as <<", "Operator::Shift"),
    ("as >>", "Operator::Shift"),
    ("as unary -", "Operator::Neg"),
];

/// Relation operators that `about_relations` (`instance.rs`) can compare across classes.
const RELATION_OPS: [&str; 7] = ["as <", "as <=", "as ≈", "as #", "as ∣", "as ∈", "as ⊆"];

struct InstInfo<'a> {
    owner: &'a str,
    heads: Vec<String>,
    /// Prerequisite classes guaranteed to be solved via `Mode::Inst` (`(class, same_first_arg)`).
    must_prereqs: Vec<(String, bool)>,
    /// All prerequisite classes that may be solved as subgoals (`(class, same_first_arg)`).
    may_prereqs: Vec<(String, bool)>,
    /// Conservative fallback when a `Mode::Inst` binder has a non-Const or reducible head.
    may_any: bool,
}

pub(super) struct Imports<'a> {
    pub view: RegistryView,
    slots: &'a [Symbol],
    /// The instances of each class, and what they are.
    classes: BTreeMap<String, (RegistryDelta, Vec<u8>)>,
    /// Modules owning at least one instance of each class.
    class_owners: BTreeMap<String, BTreeSet<&'a str>>,
    /// Per-class instance descriptors for exact reachability and head-compatibility analysis.
    class_instances: BTreeMap<String, Vec<InstInfo<'a>>>,
    /// Modules declaring each nominal type/class name.
    class_decl_mods: HashMap<String, Vec<&'a str>>,
    /// Known class names (from instances, designations, and instance prerequisites).
    known_classes: HashSet<String>,
    /// Nominal `Ind`/`CoInd` block heads (used to recognize non-class data/prop constructors).
    nominal_types: HashSet<Symbol>,
    /// Reducible `Sort`-returning definitions whose body may unfold to a class.
    reducible_type_aliases: HashSet<Symbol>,
    /// Type names known to be nominal (`Ind`/`CoInd`) and never defined as reducible aliases in `order`.
    rigid_heads: HashSet<String>,
    /// Transitive dependencies of every module in `order` (including empty-delta modules).
    deps_of: HashMap<&'a str, &'a [String]>,
    /// Notation functions (`fn f as op`) mapped to the designation `op` strings they declare.
    notations: HashMap<Symbol, Vec<String>>,
    /// Classes that declare an `as op` operator, keyed by `op`.
    op_classes: BTreeMap<String, BTreeSet<String>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Target<'a> {
    Rigid(&'a str),
    WildOnly,
    Any,
}

type Prereqs = (Vec<(String, bool)>, Vec<(String, bool)>, bool);
pub(super) type SkipDepMods = (Vec<(String, u16)>, Vec<(u16, u16)>, Vec<String>);
pub(super) type AgePairList<'a> = (Vec<(&'a str, &'a str)>, Vec<&'a str>);

#[derive(Clone, Copy, Debug)]
pub(super) enum RawArg {
    None,
    Var,
    Nat,
    Const(u32),
    Other,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum RawHypDom {
    Any,
    Const(u32, RawArg),
}

pub(super) fn collect_arena_binder_doms(
    arena: &k1_arena::Arena,
    roots: &[k1_arena::ExprId],
    visited: &mut [bool],
    out: &mut Vec<RawHypDom>,
) {
    use k1_arena::{ExprId, Tag};
    let head_and_first = |mut e: ExprId| -> (ExprId, Option<ExprId>) {
        let mut first = None;
        while let Some(n) = arena.view(e) {
            if n.tag != Tag::App { break }
            let mut kids = n.children();
            e = kids.next().unwrap();
            first = Some(kids.next().unwrap());
        }
        (e, first)
    };
    let mut record_dom = |mut dom: ExprId| {
        loop {
            while let Some(n) = arena.view(dom) {
                if n.tag != Tag::Pi { break }
                dom = n.children().nth(1).unwrap();
            }
            let (head, first_arg) = head_and_first(dom);
            let Some(hn) = arena.view(head) else { return };
            match hn.tag {
                Tag::Lam => {
                    dom = hn.children().nth(1).unwrap();
                    continue
                }
                Tag::Const => {
                    let cid = hn.operands[0];
                    let arg = match first_arg {
                        None => RawArg::None,
                        Some(arg0) => {
                            let (ah, af) = head_and_first(arg0);
                            match arena.view(ah).map(|n| (n.tag, n.operands[0])) {
                                Some((Tag::Var, _)) if af.is_none() => RawArg::Var,
                                Some((Tag::Nat, _)) => RawArg::Nat,
                                Some((Tag::Const, aid)) => RawArg::Const(aid),
                                _ => RawArg::Other,
                            }
                        }
                    };
                    out.push(RawHypDom::Const(cid, arg));
                    return
                }
                Tag::Var
                | Tag::Sort
                | Tag::Nat
                | Tag::Unit
                | Tag::Empty
                | Tag::Id
                | Tag::SEq
                | Tag::SEmpty
                | Tag::Squash
                | Tag::Sigma => return,
                _ => {
                    out.push(RawHypDom::Any);
                    return
                }
            }
        }
    };
    let mut stack: Vec<ExprId> = roots.to_vec();
    while let Some(e) = stack.pop() {
        let idx = e.index();
        if idx >= visited.len() || visited[idx] { continue }
        visited[idx] = true;
        let Some(n) = arena.view(e) else { continue };
        if matches!(n.tag, Tag::Pi | Tag::Lam | Tag::Sigma) {
            let mut kids = n.children();
            let dom = kids.next().unwrap();
            let cod = kids.next().unwrap();
            record_dom(dom);
            stack.push(dom);
            stack.push(cod);
        } else {
            for child in n.children() {
                stack.push(child);
            }
        }
    }
}

fn head_and_args(mut e: &k::Expr) -> (&k::Expr, Vec<&k::Expr>) {
    let mut args = Vec::new();
    while let k::Node::App(f, a) = &**e {
        args.push(a);
        e = f;
    }
    args.reverse();
    (e, args)
}

fn analyze_instance_ty(
    seg: &Segment,
    local: usize,
    has_heads: bool,
    known_classes: &HashSet<String>,
    reducible_heads: &HashSet<&str>,
) -> Prereqs {
    let is_parent_proj = seg.blocks.range(..=local).next_back().is_some_and(|(&start, block)| {
        local > start && nominal::layout(block).is_some_and(|(_, width)| local < start + width)
    });
    let learned = seg.learned.get(&local);
    let Ok(mut cur) = seg.row_ty(local) else { return (Vec::new(), Vec::new(), true) };
    let mut binders: Vec<(&k::Expr, u32)> = Vec::new();
    while let k::Node::Pi(dom, cod) = &**cur {
        binders.push((dom, binders.len() as u32));
        cur = cod;
    }
    let total = binders.len() as u32;
    let (_, ret_args) = head_and_args(cur);
    let ret_level = if has_heads {
        match ret_args.first().map(|e| &***e) {
            Some(k::Node::Var(v)) => total.checked_sub(1 + *v),
            _ => None,
        }
    } else {
        None
    };
    let mut must_prereqs = Vec::new();
    let mut may_prereqs = Vec::new();
    let mut may_any = false;
    for (bi, &(mut dom, depth)) in binders.iter().enumerate() {
        let mut inner_depth = 0u32;
        while let k::Node::Pi(_, cod) = &**dom {
            inner_depth += 1;
            dom = cod;
        }
        let (head, args) = head_and_args(dom);
        let is_must = (is_parent_proj && bi + 1 == binders.len())
            || learned.is_some_and(|l| l.params.get(bi).is_some_and(|(m, _)| *m == s::Mode::Inst));
        let same_arg = ret_level.is_some()
            && match args.first().map(|e| &***e) {
                Some(k::Node::Var(v)) => (depth + inner_depth).checked_sub(1 + *v) == ret_level,
                _ => false,
            };
        match &**head {
            k::Node::Const(cid, _) => {
                let Some(sym) = seg.symbol(*cid) else {
                    if is_must { may_any = true; }
                    continue
                };
                if is_must {
                    if reducible_heads.contains(sym.name.as_str()) {
                        may_any = true;
                    } else {
                        let entry = (sym.name.to_string(), same_arg);
                        must_prereqs.push(entry.clone());
                        may_prereqs.push(entry);
                    }
                } else if known_classes.contains(sym.name.as_str()) {
                    may_prereqs.push((sym.name.to_string(), same_arg));
                }
            }
            _ => {
                if is_must { may_any = true; }
            }
        }
    }
    (must_prereqs, may_prereqs, may_any)
}

/// What these modules register, in the numbering of `slots`, by module and as
/// one view.
pub(super) fn registered<'a>(order: &[String], done: &'a impl Finished, slots: &[Symbol])
    -> Result<(Vec<(&'a super::Segment, RegistryDelta)>, RegistryView)>
{
    let mut deltas = Vec::new();
    let mut ids = None;
    for name in order {
        let seg = &done[name.as_str()];
        if seg.registry_delta.is_empty() { continue }
        let ids = ids.get_or_insert_with(|| Slots::of(slots));
        let relocate = |id| {
            let sym = seg.symbol(id).ok_or_else(|| invalid("registry slot"))?;
            ids.get(sym).ok_or_else(|| invalid("registry import"))
        };
        let mut delta = seg.registry_delta.clone();
        for row in &mut delta.entries { row.decl_id = relocate(row.decl_id)? }
        for row in &mut delta.instances { row.decl_id = relocate(row.decl_id)? }
        deltas.push((seg, delta));
    }
    let view = RegistryView::merge(&deltas.iter().map(|d| &d.1).collect::<Vec<_>>());
    // Two classes can have one name, so ask for the class and not for the row.
    let mut links: HashMap<&str, (&Symbol, &DesignationRow)> = HashMap::default();
    for (seg, _) in &deltas {
        for row in seg.registry_delta.designations.iter().filter(|r| matches!(Module::linked_operator(r), Some((_, false)))) {
            let class = seg.known_as(&row.class_sym).ok_or_else(|| invalid("unknown designation class"))?;
            let (old, first) = *links.entry(&row.op).or_insert((class, row));
            if (old, &first.method_sym) != (class, &row.method_sym) {
                return Err(invalid(format_args!("imported modules give `{}` two meanings, `{}::{}` and `{}::{}`",
                    row.op, old.module, first.method_sym, class.module, row.method_sym)))
            }
        }
    }
    Ok((deltas, view))
}

impl<'a> Imports<'a> {
    /// Adds what every module depends on, whatever it asks for: the operators that
    /// its imports link, and the rules that nobody says they read.
    pub fn collect(order: &[String], done: &'a impl Finished, slots: &'a [Symbol], context: &mut Vec<u8>) -> Result<Self> {
        let mut deps_of: HashMap<&'a str, &'a [String]> = HashMap::with_capacity_and_hasher(order.len(), Default::default());
        let mut nominal_heads: HashSet<&'a str> = HashSet::default();
        let mut nominal_types: HashSet<Symbol> = HashSet::default();
        let mut reducible_heads: HashSet<&'a str> = HashSet::default();
        let mut reducible_type_aliases: HashSet<Symbol> = HashSet::default();
        let mut class_decl_mods: HashMap<String, Vec<&'a str>> = HashMap::default();
        for name in order {
            let seg = &done[name.as_str()];
            deps_of.insert(seg.name.as_str(), &seg.dependencies);
            for (i, row) in seg.declarations().iter().enumerate() {
                if seg.blocks.contains_key(&i) {
                    nominal_heads.insert(row.name.as_str());
                    nominal_types.insert(symbol(&seg.name, &row.name));
                    class_decl_mods.entry(row.name.clone()).or_default().push(seg.name.as_str());
                } else if row.reducible() {
                    reducible_heads.insert(row.name.as_str());
                    if row.may_be_class_alias {
                        reducible_type_aliases.insert(symbol(&seg.name, &row.name));
                    }
                }
            }
        }
        let rigid_heads: HashSet<String> = nominal_heads.into_iter()
            .filter(|h| !reducible_heads.contains(h))
            .map(str::to_owned)
            .collect();
        let (mut deltas, view) = registered(order, done, slots)?;
        // Sort canonically by module name so `class_hash` never shifts when an unrelated
        // import changes a module's dependency count; competing age order is stamped separately.
        deltas.sort_by(|(a, _), (b, _)| a.name.cmp(&b.name));
        let mut known_classes: HashSet<String> = HashSet::default();
        for (_, delta) in &deltas {
            for row in &delta.instances { known_classes.insert(row.class_sym.clone()); }
            for row in &delta.designations {
                if Module::declares(row) && row.class_sym != row.method_sym {
                    known_classes.insert(row.class_sym.clone());
                }
            }
        }
        for (_, builtin) in OPERATOR_CLASS_OPS { known_classes.insert(builtin.to_owned()); }
        let mut classes = BTreeMap::<String, (RegistryDelta, Vec<u8>)>::new();
        let mut class_owners = BTreeMap::<String, BTreeSet<&'a str>>::new();
        let mut class_instances = BTreeMap::<String, Vec<InstInfo<'a>>>::new();
        let mut notations = HashMap::<Symbol, Vec<String>>::default();
        let mut op_classes = BTreeMap::<String, BTreeSet<String>>::new();
        let mut designations = Vec::new();
        let mut extra_classes: Vec<String> = Vec::new();
        for (seg, delta) in &deltas {
            for (row, own) in delta.instances.iter().zip(&seg.registry_delta.instances) {
                let sym = &slots[row.decl_id as usize];
                let local = (own.decl_id as usize).checked_sub(seg.import_count())
                    .ok_or_else(|| invalid("nonlocal instance"))?;
                let sig = &seg.declarations()[local];
                let (must_prereqs, may_prereqs, may_any) =
                    analyze_instance_ty(seg, local, !row.heads.is_empty(), &known_classes, &reducible_heads);
                for (dep, _) in &must_prereqs { extra_classes.push(dep.clone()); }
                class_owners.entry(row.class_sym.clone()).or_default().insert(seg.name.as_str());
                class_instances.entry(row.class_sym.clone()).or_default().push(InstInfo {
                    owner: seg.name.as_str(),
                    heads: row.heads.clone(),
                    must_prereqs,
                    may_prereqs,
                    may_any,
                });
                // Tie order, types and reducible bodies matter even when head keys agree.
                let (rows, bytes) = classes.entry(row.class_sym.clone()).or_default();
                // The view uses replay IDs. Take class-local ordinals instead so
                // an earlier unrelated instance cannot perturb a queried class.
                rows.instances.push(InstanceRow { decl_id: rows.instances.len() as u32, ..row.clone() });
                field(bytes, sym.module.as_bytes());
                field(bytes, sym.name.as_bytes());
                bytes.extend(sig.interface);
            }
            for row in &delta.designations {
                let class_mod = seg.known_as(&row.class_sym).map_or("", |class| class.module.as_str());
                designations.push((row.op.as_str(), row.method_sym.as_str(), row.class_sym.as_str(), class_mod));
                if Module::declares(row) {
                    if row.class_sym == row.method_sym {
                        notations.entry(symbol(&seg.name, &row.class_sym)).or_default().push(row.op.clone());
                    } else {
                        op_classes.entry(row.op.clone()).or_default().insert(row.class_sym.clone());
                    }
                }
            }
        }
        known_classes.extend(extra_classes);
        // Canonical designation order so changing a module's dependency count never perturbs `context`.
        designations.sort_unstable();
        for (op, method_sym, class_sym, class_mod) in designations {
            field(context, op.as_bytes());
            field(context, method_sym.as_bytes());
            field(context, class_sym.as_bytes());
            field(context, class_mod.as_bytes());
        }
        let found = Self {
            view, slots, classes, class_owners, class_instances, class_decl_mods,
            known_classes, nominal_types, reducible_type_aliases, rigid_heads, deps_of, notations, op_classes,
        };
        for table in LAWS { context.extend(found.table_hash(table).unwrap_or_default()) }
        context.push((!found.view.table("omega").is_empty()).into());
        Ok(found)
    }

    /// Whether a reducible definition `ty`/`body` in `arena` (in uncompacted `self.slots` numbering)
    /// returns `Sort` and its body head could unfold to a class.
    pub fn may_return_class_arena(
        &self,
        arena: &k1_arena::Arena,
        mut ty: k1_arena::ExprId,
        mut body: k1_arena::ExprId,
    ) -> bool {
        use k1_arena::Tag;
        while let Some(n) = arena.view(ty) {
            if n.tag != Tag::Pi { break }
            ty = n.children().nth(1).unwrap();
        }
        if !arena.view(ty).is_some_and(|n| n.tag == Tag::Sort) { return false }
        loop {
            while let Some(n) = arena.view(body) {
                if !matches!(n.tag, Tag::Lam | Tag::Pi) { break }
                body = n.children().nth(1).unwrap();
            }
            let mut head = body;
            while let Some(n) = arena.view(head) {
                if n.tag != Tag::App { break }
                head = n.children().next().unwrap();
            }
            let Some(hn) = arena.view(head) else { return true };
            match hn.tag {
                Tag::Lam => {
                    body = hn.children().nth(1).unwrap();
                    continue
                }
                Tag::Sort
                | Tag::Nat
                | Tag::Unit
                | Tag::Empty
                | Tag::Id
                | Tag::SEq
                | Tag::SEmpty
                | Tag::Squash
                | Tag::Sigma => return false,
                Tag::Const => return match self.slots.get(hn.operands[0] as usize) {
                    Some(sym) => !self.nominal_types.contains(sym) || self.known_classes.contains(sym.name.as_str()),
                    None => true,
                },
                _ => return true,
            }
        }
    }

    /// Collect all class hypotheses that can enter `self.ctx` via binders (`Pi`/`Lam`/`Sigma`)
    /// from local `arena` roots, pre-collected remote binder domains, and `learned` defaults,
    /// using uncompacted `self.slots`.
    pub fn collect_local_hyps_arena(
        &self,
        arena: &k1_arena::Arena,
        local_roots: &[k1_arena::ExprId],
        remote_doms: &[RawHypDom],
        learned: &BTreeMap<usize, super::Learned>,
    ) -> Vec<String> {
        let mut out: BTreeSet<String> = BTreeSet::new();
        let mut doms = Vec::new();
        if !local_roots.is_empty() {
            let mut visited = vec![false; arena.nodes().len()];
            collect_arena_binder_doms(arena, local_roots, &mut visited, &mut doms);
        }
        for dom in doms.iter().chain(remote_doms) {
            match *dom {
                RawHypDom::Any => { out.insert("*".to_owned()); }
                RawHypDom::Const(cid, arg) => {
                    let Some(sym) = self.slots.get(cid as usize) else { continue };
                    if self.known_classes.contains(sym.name.as_str()) {
                        let arg_tag = match arg {
                            RawArg::None => "*",
                            RawArg::Var => "",
                            RawArg::Nat => "Nat",
                            RawArg::Const(aid) => match self.slots.get(aid as usize) {
                                Some(asym) if self.is_rigid_head(&asym.name) => asym.name.as_str(),
                                _ => "*",
                            },
                            RawArg::Other => "*",
                        };
                        out.insert(format!("{}\0{arg_tag}", sym.name));
                    } else if self.reducible_type_aliases.contains(sym) {
                        out.insert(format!("@{}", sym.module));
                    }
                }
            }
        }
        if learned.values().any(|l| l.defaults.iter().any(|(_, d)| matches!(d, super::LeftOut::Value(_)))) {
            let mut visited: HashSet<*const k::Node> = HashSet::default();
            let mut record_dom = |mut dom: &k::Expr| {
                loop {
                    while let k::Node::Pi(_, cod) = &**dom { dom = cod; }
                    let (head, args) = head_and_args(dom);
                    match &**head {
                        k::Node::Lam(_, body) => { dom = body; continue }
                        k::Node::Const(cid, _) => {
                            let Some(sym) = self.slots.get(*cid as usize) else { return };
                            if self.known_classes.contains(sym.name.as_str()) {
                                let arg_tag = match args.first() {
                                    None => "*",
                                    Some(arg0) => {
                                        let (ah, aargs) = head_and_args(arg0);
                                        match &**ah {
                                            k::Node::Var(_) if aargs.is_empty() => "",
                                            k::Node::Nat => "Nat",
                                            k::Node::Const(aid, _) => match self.slots.get(*aid as usize) {
                                                Some(asym) if self.is_rigid_head(&asym.name) => asym.name.as_str(),
                                                _ => "*",
                                            },
                                            _ => "*",
                                        }
                                    }
                                };
                                out.insert(format!("{}\0{arg_tag}", sym.name));
                            } else if self.reducible_type_aliases.contains(sym) {
                                out.insert(format!("@{}", sym.module));
                            }
                            return
                        }
                        k::Node::Var(_)
                        | k::Node::Sort(_)
                        | k::Node::Nat
                        | k::Node::Unit(_)
                        | k::Node::Empty(_)
                        | k::Node::Id(..)
                        | k::Node::SEq(..)
                        | k::Node::SEmpty(_)
                        | k::Node::Squash(_)
                        | k::Node::Sigma(..) => return,
                        _ => {
                            out.insert("*".to_owned());
                            return
                        }
                    }
                }
            };
            let mut walk_expr = |root: &k::Expr| {
                let mut stack = vec![root];
                while let Some(e) = stack.pop() {
                    if !visited.insert(std::ptr::from_ref(&**e)) { continue }
                    match &**e {
                        k::Node::Pi(dom, cod) | k::Node::Lam(dom, cod) | k::Node::Sigma(dom, cod) => {
                            record_dom(dom);
                            stack.push(dom);
                            stack.push(cod);
                        }
                        k::Node::App(a, b)
                        | k::Node::ElimEmpty(a, b)
                        | k::Node::Refl(a, b)
                        | k::Node::SRefl(a, b)
                        | k::Node::ElimSEmpty(a, b)
                        | k::Node::MkSquash(a, b) => {
                            stack.push(a);
                            stack.push(b);
                        }
                        k::Node::Pair(a, b, c)
                        | k::Node::Id(a, b, c)
                        | k::Node::J(a, b, c)
                        | k::Node::SEq(a, b, c)
                        | k::Node::ElimSquash(a, b, c) => {
                            stack.push(a);
                            stack.push(b);
                            stack.push(c);
                        }
                        k::Node::ElimNat(a, b, c, d) => {
                            stack.push(a);
                            stack.push(b);
                            stack.push(c);
                            stack.push(d);
                        }
                        k::Node::Fst(a)
                        | k::Node::Snd(a)
                        | k::Node::Squash(a)
                        | k::Node::UnsquashEmpty(a)
                        | k::Node::Succ(a) => stack.push(a),
                        k::Node::Var(_)
                        | k::Node::Const(..)
                        | k::Node::Sort(_)
                        | k::Node::Unit(_)
                        | k::Node::Triv(_)
                        | k::Node::Empty(_)
                        | k::Node::SEmpty(_)
                        | k::Node::Nat
                        | k::Node::Zero
                        | k::Node::NatLit(_)
                        | k::Node::NatBig(_) => {}
                    }
                }
            };
            for l in learned.values() {
                for (_, d) in &l.defaults {
                    if let super::LeftOut::Value(x) = d { walk_expr(x); }
                }
            }
        }
        out.into_iter().collect()
    }

    /// Most modules use the instances of a few classes.
    fn class_hash(&self, class: &str) -> Option<Hash> {
        let (rows, bytes) = self.classes.get(class)?;
        Some(digest(&[rows.class_hashes()[class].as_slice(), bytes].concat()))
    }

    /// The rows of a table with the names of what they are about. A slot is another number
    /// as soon as a module before it has one more declaration.
    fn table_hash(&self, table: &str) -> Option<Hash> {
        let rows = self.view.table(table);
        if rows.is_empty() { return None }
        let mut bytes = vec![];
        for row in rows {
            let sym = &self.slots[row.decl_id as usize];
            for text in [&row.head, &sym.module, &sym.name] { field(&mut bytes, text.as_bytes()) }
            bytes.extend(row.priority.to_le_bytes());
            bytes.extend(row.payload_hash);
        }
        Some(digest(&bytes))
    }

    /// What a module found that read these.
    pub fn stamp(&self, reads: &RegistryReads) -> Vec<u8> {
        let mut bytes = Vec::new();
        for (keys, classes) in [(&reads.classes, true), (&reads.tables, false)] {
            bytes.extend((keys.len() as u32).to_le_bytes());
            for key in keys {
                field(&mut bytes, key.as_bytes());
                let hash = if classes { self.class_hash(key) } else { self.table_hash(key) };
                bytes.push(hash.is_some().into());
                bytes.extend(hash.iter().flatten());
            }
        }
        bytes
    }

    fn age_key(&self, module: &'a str) -> (usize, &'a str) {
        (self.deps_of.get(module).map_or(0, |deps| deps.len()), module)
    }

    fn is_rigid_head(&self, h: &str) -> bool {
        h == "Nat" || (!h.is_empty() && h.bytes().all(|b| b.is_ascii_digit())) || self.rigid_heads.contains(h)
    }

    fn head_compat(&self, a: &str, b: &str) -> bool {
        a == b || a == "_" || b == "_" || !self.is_rigid_head(a) || !self.is_rigid_head(b)
    }

    fn heads_compat(&self, a: &[String], b: &[String]) -> bool {
        a.len() == b.len() && a.iter().zip(b).all(|(x, y)| self.head_compat(x, y))
    }

    fn unified_head<'b>(&self, a: &'b [String], b: &'b [String]) -> Option<&'b str> {
        if let Some(h) = a.first() && h != "_" && self.is_rigid_head(h) {
            return Some(h.as_str())
        }
        if let Some(h) = b.first() && h != "_" && self.is_rigid_head(h) {
            return Some(h.as_str())
        }
        None
    }

    fn matches_target(&self, inst: &InstInfo<'a>, target: Target<'_>) -> bool {
        let Some(ih) = inst.heads.first() else { return true };
        match target {
            Target::Any => true,
            Target::Rigid(h) => self.head_compat(h, ih),
            Target::WildOnly => ih == "_" || !self.is_rigid_head(ih),
        }
    }

    /// Exact pairs `(a, b)` (`a < b`) of distinct modules whose relative `(deps.len(), name)`
    /// age order can affect instance/operator/notation selection for `reads`, `loaded`, and
    /// `local_hyps`, together with `brings_dst` (modules that can appear as targets of `names.brings`).
    fn age_pairs_and_brings(
        &self,
        reads: &RegistryReads,
        loaded: &[u32],
        local_hyps: Option<&[String]>,
    ) -> (Vec<(&'a str, &'a str)>, Vec<&'a str>) {
        let mut class_mods: BTreeSet<&'a str> = BTreeSet::new();
        let mut rigid_in_reads: Vec<&str> = Vec::new();
        {
            let mut seen_rigid: HashSet<&str> = HashSet::default();
            for class in &reads.classes {
                if let Some(owners) = self.class_owners.get(class) {
                    class_mods.extend(owners.iter().copied());
                }
                if let Some(insts) = self.class_instances.get(class) {
                    for inst in insts {
                        if let Some(h) = inst.heads.first()
                            && h != "_"
                            && self.is_rigid_head(h)
                            && seen_rigid.insert(h.as_str())
                        {
                            rigid_in_reads.push(h.as_str());
                        }
                    }
                }
            }
        }
        let mut brings_dst = class_mods.clone();
        let mut pairs: BTreeSet<(&'a str, &'a str)> = BTreeSet::new();
        let mut add_pair = |x: &'a str, y: &'a str| {
            if x != y {
                pairs.insert(if x < y { (x, y) } else { (y, x) });
            }
        };

        // Collect all competing `(c1, i, c2, j, target)` instance pairs.
        // When both instances have wildcard/non-rigid heads, partition the goal's head
        // into `WildOnly` (abstract type variable) plus each concrete rigid head present
        // in `reads.classes`, so disjoint types (e.g. `Nat` vs `Rat` or `List`) never mix.
        let mut competing: Vec<(&str, usize, &str, usize, Target<'_>)> = Vec::new();

        // 1. Within a single searched class: competing compatible instances.
        for class in &reads.classes {
            let Some(insts) = self.class_instances.get(class) else { continue };
            for i in 0..insts.len() {
                for j in i + 1..insts.len() {
                    if self.heads_compat(&insts[i].heads, &insts[j].heads) {
                        if let Some(h) = self.unified_head(&insts[i].heads, &insts[j].heads) {
                            competing.push((class.as_str(), i, class.as_str(), j, Target::Rigid(h)));
                        } else {
                            competing.push((class.as_str(), i, class.as_str(), j, Target::WildOnly));
                            for &h in &rigid_in_reads {
                                competing.push((class.as_str(), i, class.as_str(), j, Target::Rigid(h)));
                            }
                        }
                    }
                }
            }
        }

        // 2. Across searched classes sharing an operator (`declared.rs`) or relation (`about_relations`).
        let mut by_op: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for (op, classes) in &self.op_classes {
            for c in classes {
                if reads.classes.contains(c) && self.class_instances.contains_key(c) {
                    by_op.entry(op.as_str()).or_default().push(c.as_str());
                }
            }
        }
        for (builtin_op, builtin_class) in OPERATOR_CLASS_OPS {
            if reads.classes.contains(builtin_class) && self.class_instances.contains_key(builtin_class) {
                let list = by_op.entry(builtin_op).or_default();
                if !list.contains(&builtin_class) { list.push(builtin_class); }
            }
        }
        for classes in by_op.values() {
            for i in 0..classes.len() {
                for j in i + 1..classes.len() {
                    let (Some(a), Some(b)) = (self.class_instances.get(classes[i]), self.class_instances.get(classes[j])) else { continue };
                    for (ia, inst_a) in a.iter().enumerate() {
                        for (ib, inst_b) in b.iter().enumerate() {
                            let compat = match (inst_a.heads.first(), inst_b.heads.first()) {
                                (Some(x), Some(y)) => self.head_compat(x, y),
                                _ => true,
                            };
                            if compat {
                                if let Some(h) = self.unified_head(&inst_a.heads, &inst_b.heads) {
                                    competing.push((classes[i], ia, classes[j], ib, Target::Rigid(h)));
                                } else {
                                    competing.push((classes[i], ia, classes[j], ib, Target::WildOnly));
                                    for &h in &rigid_in_reads {
                                        competing.push((classes[i], ia, classes[j], ib, Target::Rigid(h)));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        // Relation classes (`about_relations`): only instances with matching carrier heads compete.
        let mut rel_classes = Vec::new();
        for op in RELATION_OPS {
            if let Some(cs) = by_op.get(op) {
                for &c in cs { if !rel_classes.contains(&c) { rel_classes.push(c); } }
            }
        }
        for i in 0..rel_classes.len() {
            for j in i + 1..rel_classes.len() {
                let (Some(a), Some(b)) = (self.class_instances.get(rel_classes[i]), self.class_instances.get(rel_classes[j])) else { continue };
                for (ia, inst_a) in a.iter().enumerate() {
                    for (ib, inst_b) in b.iter().enumerate() {
                        let compat = match (inst_a.heads.first(), inst_b.heads.first()) {
                            (Some(x), Some(y)) => self.head_compat(x, y),
                            _ => true,
                        };
                        if compat {
                            if let Some(h) = self.unified_head(&inst_a.heads, &inst_b.heads) {
                                competing.push((rel_classes[i], ia, rel_classes[j], ib, Target::Rigid(h)));
                            } else {
                                competing.push((rel_classes[i], ia, rel_classes[j], ib, Target::WildOnly));
                                for &h in &rigid_in_reads {
                                    competing.push((rel_classes[i], ia, rel_classes[j], ib, Target::Rigid(h)));
                                }
                            }
                        }
                    }
                }
            }
        }

        // 3. Loaded notations (`two_types.rs`, `notation.rs`, `declared.rs`).
        // Notation-vs-notation pairs compete directly; notation-vs-class pairs compete
        // against reachable modules of classes linked to the same operator (class-vs-class
        // competition is already handled with head/target precision in sections 1–2).
        let mut op_groups: BTreeMap<&str, BTreeSet<&'a str>> = BTreeMap::new();
        for &slot in loaded {
            let sym = &self.slots[slot as usize];
            if sym.module == "#tactics" { continue }
            if let Some(ops) = self.notations.get(sym) {
                brings_dst.insert(sym.module.as_str());
                for op in ops {
                    op_groups.entry(op.as_str()).or_default().insert(sym.module.as_str());
                }
            }
        }
        let mut notation_vs_class: Vec<(Vec<&'a str>, &str)> = Vec::new();
        for (op, not_mods) in op_groups {
            let not_list: Vec<&'a str> = not_mods.into_iter().collect();
            for i in 0..not_list.len() {
                for j in i + 1..not_list.len() {
                    add_pair(not_list[i], not_list[j]);
                }
            }
            let mut op_cls: Vec<&str> = Vec::new();
            if let Some(classes) = self.op_classes.get(op) {
                for c in classes {
                    if reads.classes.contains(c) && self.class_instances.contains_key(c) {
                        op_cls.push(c.as_str());
                    }
                }
            }
            for (builtin_op, builtin_class) in OPERATOR_CLASS_OPS {
                if builtin_op == op && reads.classes.contains(builtin_class)
                    && self.class_instances.contains_key(builtin_class)
                    && !op_cls.contains(&builtin_class)
                {
                    op_cls.push(builtin_class);
                }
            }
            for c in op_cls {
                notation_vs_class.push((not_list.clone(), c));
            }
        }

        // Solve least fixed point for per-(class, target) liveness and reachable modules.
        if !competing.is_empty() || !notation_vs_class.is_empty() {
            let mut hyp_any = local_hyps.is_none();
            let mut hyp_by_class: HashMap<&str, Vec<&str>> = HashMap::default();
            let mut hyp_alias_mods: Vec<&str> = Vec::new();
            if let Some(hyps) = local_hyps {
                for entry in hyps {
                    if entry == "*" {
                        hyp_any = true;
                    } else if let Some(m) = entry.strip_prefix('@') {
                        hyp_alias_mods.push(m);
                    } else if let Some((cls, tag)) = entry.split_once('\0') {
                        hyp_by_class.entry(cls).or_default().push(tag);
                    }
                }
            }
            let has_local_hyp = |c: &str, t: Target<'_>| -> bool {
                if hyp_any { return true }
                if let Some(tags) = hyp_by_class.get(c) {
                    let matched = tags.iter().any(|&tag| match t {
                        Target::Any => true,
                        Target::WildOnly => tag.is_empty() || tag == "*",
                        Target::Rigid(h) => tag == "*" || tag == h,
                    });
                    if matched { return true }
                }
                if !hyp_alias_mods.is_empty() {
                    let Some(decl_mods) = self.class_decl_mods.get(c) else { return true };
                    for &am in &hyp_alias_mods {
                        if decl_mods.iter().any(|&cm| {
                            am == cm || self.deps_of.get(am).is_some_and(|ds| ds.iter().any(|d| d == cm))
                        }) {
                            return true
                        }
                    }
                }
                false
            };

            let mut queries: Vec<(&str, Target<'_>)> = Vec::new();
            let mut seen_q: HashSet<(&str, Target<'_>)> = HashSet::default();
            let mut stack: Vec<(&str, Target<'_>)> = Vec::new();
            for &(c1, _, c2, _, t) in &competing {
                for q in [(c1, t), (c2, t)] {
                    if seen_q.insert(q) {
                        queries.push(q);
                        stack.push(q);
                    }
                }
            }
            for &(_, c) in &notation_vs_class {
                let q = (c, Target::Any);
                if seen_q.insert(q) {
                    queries.push(q);
                    stack.push(q);
                }
            }
            while let Some((c, t)) = stack.pop() {
                if !reads.classes.contains(c) { continue }
                let Some(insts) = self.class_instances.get(c) else { continue };
                for inst in insts {
                    if !self.matches_target(inst, t) { continue }
                    for (dep, same) in inst.must_prereqs.iter().chain(&inst.may_prereqs) {
                        let sub = if *same { t } else { Target::Any };
                        let q = (dep.as_str(), sub);
                        if seen_q.insert(q) {
                            queries.push(q);
                            stack.push(q);
                        }
                    }
                }
            }

            let mut state: HashMap<(&str, Target<'_>), Option<BTreeSet<&'a str>>> =
                HashMap::with_capacity_and_hasher(queries.len(), Default::default());
            for &(c, t) in &queries {
                let local_ok = reads.classes.contains(c) && has_local_hyp(c, t);
                state.insert((c, t), local_ok.then(BTreeSet::new));
            }

            loop {
                let mut changed = false;
                for &(c, t) in &queries {
                    if !reads.classes.contains(c) { continue }
                    let Some(insts) = self.class_instances.get(c) else { continue };
                    for inst in insts {
                        if !self.matches_target(inst, t) { continue }
                        let alive = inst.must_prereqs.iter().all(|(dep, same)| {
                            let sub = if *same { t } else { Target::Any };
                            state.get(&(dep.as_str(), sub)).is_some_and(Option::is_some)
                        });
                        if !alive { continue }
                        let mut add: Vec<&'a str> = vec![inst.owner];
                        for (dep, same) in &inst.may_prereqs {
                            let sub = if *same { t } else { Target::Any };
                            if let Some(Some(mods)) = state.get(&(dep.as_str(), sub)) {
                                add.extend(mods.iter().copied());
                            }
                        }
                        if inst.may_any {
                            add.extend(class_mods.iter().copied());
                        }
                        let slot = state.get_mut(&(c, t)).unwrap();
                        if slot.is_none() {
                            *slot = Some(BTreeSet::new());
                            changed = true;
                        }
                        let set = slot.as_mut().unwrap();
                        for m in add {
                            if set.insert(m) { changed = true; }
                        }
                    }
                }
                if !changed { break }
            }

            let inst_reach = |inst: &InstInfo<'a>, t: Target<'_>| -> Option<BTreeSet<&'a str>> {
                let alive = inst.must_prereqs.iter().all(|(dep, same)| {
                    let sub = if *same { t } else { Target::Any };
                    state.get(&(dep.as_str(), sub)).is_some_and(Option::is_some)
                });
                if !alive { return None }
                let mut mods = BTreeSet::new();
                mods.insert(inst.owner);
                for (dep, same) in &inst.may_prereqs {
                    let sub = if *same { t } else { Target::Any };
                    if let Some(Some(sub_mods)) = state.get(&(dep.as_str(), sub)) {
                        mods.extend(sub_mods.iter().copied());
                    }
                }
                if inst.may_any {
                    mods.extend(class_mods.iter().copied());
                }
                Some(mods)
            };

            // `max(A) < max(B)` depends ONLY on cross-comparisons `(a, b) ∈ A × B`.
            for &(c1, i1, c2, i2, t) in &competing {
                let inst1 = &self.class_instances[c1][i1];
                let inst2 = &self.class_instances[c2][i2];
                if let (Some(m1), Some(m2)) = (inst_reach(inst1, t), inst_reach(inst2, t)) {
                    for &a in &m1 {
                        for &b in &m2 {
                            add_pair(a, b);
                        }
                    }
                }
            }
            for (not_mods, c) in &notation_vs_class {
                if let Some(Some(cls_mods)) = state.get(&(*c, Target::Any)) {
                    for &nm in not_mods {
                        for &cm in cls_mods {
                            add_pair(nm, cm);
                        }
                    }
                }
            }
        }

        (pairs.into_iter().collect(), brings_dst.into_iter().collect())
    }

    /// Compact age-pair and `brings` metadata for receipt-level skipping from
    /// precomputed `(age_pairs, brings_dst)` for `reads` (and optional `test_reads`).
    pub fn skip_dep_mods_from(
        &self,
        reads_pairs: Vec<(&'a str, &'a str)>,
        reads_brings: Vec<&'a str>,
        test_pairs: Option<AgePairList<'a>>,
    ) -> SkipDepMods {
        let (mut pair_set, mut brings_set): (BTreeSet<(&'a str, &'a str)>, BTreeSet<&'a str>) =
            (reads_pairs.into_iter().collect(), reads_brings.into_iter().collect());
        if let Some((p, b)) = test_pairs {
            pair_set.extend(p);
            brings_set.extend(b);
        }
        let mut mod_list: Vec<&'a str> = Vec::new();
        let mut mod_idx: HashMap<&'a str, u16> = HashMap::default();
        let mut age_pairs = Vec::with_capacity(pair_set.len());
        for (a, b) in pair_set {
            let ia = *mod_idx.entry(a).or_insert_with(|| {
                let idx = mod_list.len() as u16;
                mod_list.push(a);
                idx
            });
            let ib = *mod_idx.entry(b).or_insert_with(|| {
                let idx = mod_list.len() as u16;
                mod_list.push(b);
                idx
            });
            age_pairs.push((ia, ib));
        }
        let age_mods = mod_list.into_iter()
            .map(|m| (m.to_owned(), self.deps_of.get(m).map_or(0, |d| d.len() as u16)))
            .collect();
        let brings_dst = brings_set.into_iter().map(str::to_owned).collect();
        (age_mods, age_pairs, brings_dst)
    }

    /// Stamp registry reads together with precomputed `(age_pairs, brings_dst)`
    /// for loaded modules and searched classes.
    pub fn stamp_with_pairs(
        &self,
        reads: &RegistryReads,
        loaded: &[u32],
        age_pairs: &[(&'a str, &'a str)],
        brings_dst: &[&'a str],
    ) -> Vec<u8> {
        let mut bytes = self.stamp(reads);
        bytes.extend((age_pairs.len() as u32).to_le_bytes());
        for &(a, b) in age_pairs {
            field(&mut bytes, a.as_bytes());
            field(&mut bytes, b.as_bytes());
            bytes.push((self.age_key(a) < self.age_key(b)).into());
        }
        bytes.extend((brings_dst.len() as u32).to_le_bytes());
        if !brings_dst.is_empty() {
            let mut dst_index: HashMap<&str, usize> = HashMap::with_capacity_and_hasher(brings_dst.len(), Default::default());
            for (i, &dst) in brings_dst.iter().enumerate() {
                field(&mut bytes, dst.as_bytes());
                dst_index.insert(dst, i);
            }
            let mut src_mods: BTreeSet<&str> = brings_dst.iter().copied().collect();
            for &slot in loaded {
                let m = self.slots[slot as usize].module.as_str();
                if m != "#tactics" { src_mods.insert(m); }
            }
            bytes.extend((src_mods.len() as u32).to_le_bytes());
            let bit_bytes = brings_dst.len().div_ceil(8);
            let mut bits = vec![0u8; bit_bytes];
            for src in src_mods {
                field(&mut bytes, src.as_bytes());
                bits.fill(0);
                if let Some(&bit) = dst_index.get(src) {
                    bits[bit / 8] |= 1u8 << (bit % 8);
                }
                if let Some(&deps) = self.deps_of.get(src) {
                    for dep in deps {
                        if let Some(&bit) = dst_index.get(dep.as_str()) {
                            bits[bit / 8] |= 1u8 << (bit % 8);
                        }
                    }
                }
                bytes.extend_from_slice(&bits);
            }
        }
        bytes
    }

    /// Stamp registry reads together with the exact relative age bit for each competing
    /// instance/notation module pair and the `names.brings(src, dst)` reachability matrix,
    /// returning the stamped bytes alongside `(age_pairs, brings_dst)` for reuse.
    pub fn stamp_with_brings(
        &self,
        reads: &RegistryReads,
        loaded: &[u32],
        local_hyps: Option<&[String]>,
    ) -> (Vec<u8>, Vec<(&'a str, &'a str)>, Vec<&'a str>) {
        let (age_pairs, brings_dst) = self.age_pairs_and_brings(reads, loaded, local_hyps);
        let bytes = self.stamp_with_pairs(reads, loaded, &age_pairs, &brings_dst);
        (bytes, age_pairs, brings_dst)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn segment_registry_sidecar_round_trip_and_missing_default() {
        let dir = std::env::temp_dir().join(format!("k1-reg-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let build = super::super::build(&dir, &[("m", "axiom x: Nat;")]).unwrap();
        let seg = &build.modules["m"];

        assert_eq!(seg.load_registry().unwrap(), RegistryDelta::default());

        let delta = RegistryDelta {
            instances: vec![InstanceRow { class_sym: "Eq".into(), heads: vec!["Nat".into()],
                decl_id: 0, priority: 10, specificity: 2 }],
            designations: vec![DesignationRow { op: "==".into(), class_sym: "Eq".into(),
                method_sym: "Eq::eq".into() }],
            entries: vec![RegistryRow { table: "simp_rule".into(), head: "x".into(),
                decl_id: 0, priority: 0, payload_hash: [0x11; 32] }],
        };
        seg.write_registry(&delta).unwrap();
        assert_eq!(seg.load_registry().unwrap(), delta);

        // Corrupting the sidecar is rejected cleanly.
        let mut raw = std::fs::read(seg.registry_path()).unwrap();
        *raw.last_mut().unwrap() ^= 0xff;
        std::fs::write(seg.registry_path(), raw).unwrap();
        assert!(seg.load_registry().is_err());

        std::fs::remove_dir_all(&dir).unwrap();
    }
}
