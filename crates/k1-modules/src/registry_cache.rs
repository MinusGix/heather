//! Import-scoped registry dependencies for the segment cache.
use heather_k1::hash::{HashMap, HashSet};
use super::registry::*;
use super::storage::RawInstBinder;
use super::{Finished, Hash, Learned, Module, Row, Segment, Slots, Symbol, digest, field, invalid, k, nominal, s, symbol};
use std::{cell::RefCell, collections::{BTreeMap, BTreeSet}, io::Result, sync::Arc};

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
    heads: &'a [String],
    /// Prerequisite classes guaranteed to be solved via `Mode::Inst` (`(class, same_first_arg)`).
    must_prereqs: Vec<(&'static str, bool)>,
    /// All prerequisite classes that may be solved as subgoals (`(class, same_first_arg)`).
    may_prereqs: Vec<(&'static str, bool)>,
    /// Conservative fallback when a `Mode::Inst` binder has a non-Const or reducible head.
    may_any: bool,
}

pub(super) struct Imports<'a> {
    pub view: Arc<RegistryView>,
    slots: &'a [Symbol],
    /// Instances per class in canonical module-name order, indexed into `seg.registry_delta.instances`.
    inst_by_class: HashMap<&'a str, Vec<(&'a Segment, usize)>>,
    /// Lazily computed `class_hash` entries (populated only for classes in `reads.classes`).
    class_hash_cache: RefCell<HashMap<String, Option<Hash>>>,
    /// Lazily computed `table_hash` entries (populated only for tables in `reads.tables` or `LAWS`).
    table_hash_cache: RefCell<HashMap<String, Option<Hash>>>,
    /// Modules declaring each nominal type/class name.
    class_decl_mods: HashMap<&'static str, Vec<&'a str>>,
    /// Known class names (from instances, designations, and instance prerequisites).
    known_classes: HashSet<&'a str>,
    /// Nominal `Ind`/`CoInd` block heads (used to recognize non-class data/prop constructors).
    nominal_types: HashSet<Symbol>,
    /// Reducible declaration names across `order`.
    reducible_heads: HashSet<&'static str>,
    /// Reducible `Sort`-returning definitions whose body may unfold to a class.
    reducible_type_aliases: HashSet<Symbol>,
    /// Type names known to be nominal (`Ind`/`CoInd`) and never defined as reducible aliases in `order`.
    rigid_heads: HashSet<&'static str>,
    /// Transitive dependencies of every module in `order` (including empty-delta modules).
    deps_of: HashMap<&'a str, &'a [String]>,
    /// Notation functions (`fn f as op`) mapped to the designation `op` strings they declare.
    notations: HashMap<Symbol, Vec<&'a str>>,
    /// Classes that declare an `as op` operator, keyed by `op`.
    op_classes: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Target<'a> {
    Rigid(&'a str),
    WildOnly,
    Any,
}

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
    visited: &mut [u8],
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
        if idx >= visited.len() || (visited[idx] & 1) != 0 { continue }
        visited[idx] |= 1;
        let Some(n) = arena.view(e) else { continue };
        if matches!(n.tag, Tag::Pi | Tag::Lam | Tag::Sigma) {
            let mut kids = n.children();
            let dom = kids.next().unwrap();
            let cod = kids.next().unwrap();
            let didx = dom.index();
            if didx < visited.len() {
                if (visited[didx] & 2) == 0 {
                    visited[didx] |= 2;
                    record_dom(dom);
                }
            } else {
                record_dom(dom);
            }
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

/// Extract importer-independent binder descriptors for one instance directly from
/// a segment's lazily decoded `row_ty` (cached once per segment instance).
pub(super) fn extract_raw_inst_binders(seg: &Segment, inst_idx: usize) -> Option<Box<[RawInstBinder]>> {
    let row = seg.registry_delta.instances.get(inst_idx)?;
    let local = (row.decl_id as usize).checked_sub(seg.import_count())?;
    let is_parent_proj = seg.blocks.range(..=local).next_back().is_some_and(|(&start, block)| {
        local > start && nominal::layout(block).is_some_and(|(_, width)| local < start + width)
    });
    let learned = seg.learned.get(&local);
    let mut cur = seg.row_ty(local).ok()?;
    let mut binders: Vec<(&k::Expr, u32)> = Vec::new();
    while let k::Node::Pi(dom, cod) = &**cur {
        binders.push((dom, binders.len() as u32));
        cur = cod;
    }
    let total = binders.len() as u32;
    let (_, ret_args) = head_and_args(cur);
    let ret_level = if !row.heads.is_empty() {
        match ret_args.first().map(|e| &***e) {
            Some(k::Node::Var(v)) => total.checked_sub(1 + *v),
            _ => None,
        }
    } else {
        None
    };
    let mut out = Vec::with_capacity(binders.len());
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
        let head = match &**head {
            k::Node::Const(cid, _) => seg.symbol(*cid).map(|sym| sym.text()),
            _ => None,
        };
        out.push(RawInstBinder { head, is_must, same_arg });
    }
    Some(out.into_boxed_slice())
}

/// Same as [`extract_raw_inst_binders`], walking the checking `Arena` directly during
/// cold segment materialization so `row_ty` never needs wire decoding.
pub(super) fn extract_raw_inst_binders_arena(
    arena: &k1_arena::Arena,
    all: &[Symbol],
    schema: &[Row],
    learned_map: &BTreeMap<usize, Learned>,
    import_len: usize,
    loaded_len: usize,
    row: &InstanceRow,
) -> Option<Box<[RawInstBinder]>> {
    use k1_arena::{ExprId, Tag};
    let local = (row.decl_id as usize).checked_sub(loaded_len)?;
    let is_parent_proj = schema.get(local)?.1 == nominal::GENERATED;
    let learned = learned_map.get(&local);
    let mut cur = arena.decl_type((import_len + local) as u32).ok()?;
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
    let mut binders: Vec<(ExprId, u32)> = Vec::new();
    while let Some(n) = arena.view(cur) {
        if n.tag != Tag::Pi { break }
        let mut kids = n.children();
        let dom = kids.next().unwrap();
        let cod = kids.next().unwrap();
        binders.push((dom, binders.len() as u32));
        cur = cod;
    }
    let total = binders.len() as u32;
    let (_, first_ret_arg) = head_and_first(cur);
    let ret_level = if !row.heads.is_empty() {
        first_ret_arg
            .and_then(|a| arena.view(a))
            .filter(|n| n.tag == Tag::Var)
            .and_then(|n| total.checked_sub(1 + n.operands[0]))
    } else {
        None
    };
    let mut out = Vec::with_capacity(binders.len());
    for (bi, &(mut dom, depth)) in binders.iter().enumerate() {
        let mut inner_depth = 0u32;
        while let Some(n) = arena.view(dom) {
            if n.tag != Tag::Pi { break }
            inner_depth += 1;
            dom = n.children().nth(1).unwrap();
        }
        let (head, first_arg) = head_and_first(dom);
        let is_must = (is_parent_proj && bi + 1 == binders.len())
            || learned.is_some_and(|l| l.params.get(bi).is_some_and(|(m, _)| *m == s::Mode::Inst));
        let same_arg = ret_level.is_some()
            && first_arg
                .and_then(|a| arena.view(a))
                .filter(|n| n.tag == Tag::Var)
                .is_some_and(|n| (depth + inner_depth).checked_sub(1 + n.operands[0]) == ret_level);
        let head = arena
            .view(head)
            .filter(|n| n.tag == Tag::Const)
            .and_then(|n| all.get(n.operands[0] as usize))
            .map(|sym| sym.text());
        out.push(RawInstBinder { head, is_must, same_arg });
    }
    Some(out.into_boxed_slice())
}

/// What these modules register, in the numbering of `slots`, returning the
/// non-empty-delta segments and one shared merged view.
pub(super) fn registered<'a>(order: &[String], done: &'a impl Finished, ids: &Slots)
    -> Result<(Vec<&'a super::Segment>, Arc<RegistryView>)>
{
    let mut segs: Vec<&'a super::Segment> = Vec::new();
    let mut raw_deltas: Vec<&'a RegistryDelta> = Vec::new();
    for name in order {
        let seg = &done[name.as_str()];
        if seg.registry_delta.is_empty() { continue }
        segs.push(seg);
        raw_deltas.push(&seg.registry_delta);
    }
    let view = RegistryView::merge_relocated(&raw_deltas, |idx, id| {
        let sym = segs[idx].symbol(id).ok_or_else(|| invalid("registry slot"))?;
        ids.get(sym).ok_or_else(|| invalid("registry import"))
    })?;
    // Two classes can have one name, so ask for the class and not for the row.
    let mut links: HashMap<&str, (&Symbol, &DesignationRow)> = HashMap::default();
    for &seg in &segs {
        for row in seg.registry_delta.designations.iter().filter(|r| matches!(Module::linked_operator(r), Some((_, false)))) {
            let class = seg.known_as(&row.class_sym).ok_or_else(|| invalid("unknown designation class"))?;
            let (old, first) = *links.entry(&row.op).or_insert((class, row));
            if (old, &first.method_sym) != (class, &row.method_sym) {
                return Err(invalid(format_args!("imported modules give `{}` two meanings, `{}::{}` and `{}::{}`",
                    row.op, old.module, first.method_sym, class.module, row.method_sym)))
            }
        }
    }
    Ok((segs, Arc::new(view)))
}

impl<'a> Imports<'a> {
    /// Adds what every module depends on, whatever it asks for: the operators that
    /// its imports link, and the rules that nobody says they read.
    pub fn collect(order: &[String], done: &'a impl Finished, slots: &'a [Symbol], slot_ids: &Slots, context: &mut Vec<u8>) -> Result<Self> {
        let mut deps_of: HashMap<&'a str, &'a [String]> = HashMap::with_capacity_and_hasher(order.len(), Default::default());
        let mut nominal_heads: HashSet<&'static str> = HashSet::default();
        let mut nominal_types: HashSet<Symbol> = HashSet::default();
        let mut reducible_heads: HashSet<&'static str> = HashSet::default();
        let mut reducible_type_aliases: HashSet<Symbol> = HashSet::default();
        let mut class_decl_mods: HashMap<&'static str, Vec<&'a str>> = HashMap::default();
        for name in order {
            let seg = &done[name.as_str()];
            deps_of.insert(seg.name.as_str(), &seg.dependencies);
            for &(head_name, sym) in &seg.meta.nominal_heads {
                nominal_heads.insert(head_name);
                nominal_types.insert(sym);
                class_decl_mods.entry(head_name).or_default().push(seg.name.as_str());
            }
            for &head_name in &seg.meta.reducible_heads {
                reducible_heads.insert(head_name);
            }
            for &sym in &seg.meta.reducible_class_aliases {
                reducible_type_aliases.insert(sym);
            }
        }
        let rigid_heads: HashSet<&'static str> = nominal_heads.into_iter()
            .filter(|h| !reducible_heads.contains(h))
            .collect();
        let (mut segs, view) = registered(order, done, slot_ids)?;
        // Sort canonically by module name so `class_hash` never shifts when an unrelated
        // import changes a module's dependency count; competing age order is stamped separately.
        segs.sort_by(|a, b| a.name.cmp(&b.name));
        let mut known_classes: HashSet<&'a str> = HashSet::default();
        let mut inst_by_class: HashMap<&'a str, Vec<(&'a Segment, usize)>> = HashMap::default();
        let mut notations = HashMap::<Symbol, Vec<&'a str>>::default();
        let mut op_classes = BTreeMap::<&'a str, BTreeSet<&'a str>>::new();
        let mut designations = Vec::new();
        for &seg in &segs {
            for (inst_idx, row) in seg.registry_delta.instances.iter().enumerate() {
                if row.decl_id as usize >= seg.import_count() {
                    // Validated locally; keep exact error on corrupt delta.
                } else {
                    return Err(invalid("nonlocal instance"))
                }
                known_classes.insert(row.class_sym.as_str());
                inst_by_class.entry(row.class_sym.as_str()).or_default().push((seg, inst_idx));
                if let Some(binders) = seg.raw_instance_binders(inst_idx) {
                    for b in binders {
                        if b.is_must && let Some(h) = b.head && !reducible_heads.contains(h) {
                            known_classes.insert(h);
                        }
                    }
                }
            }
            for row in &seg.registry_delta.designations {
                let class_mod = seg.known_as(&row.class_sym).map_or("", |class| class.module.as_str());
                designations.push((row.op.as_str(), row.method_sym.as_str(), row.class_sym.as_str(), class_mod));
                if Module::declares(row) {
                    if row.class_sym == row.method_sym {
                        notations.entry(symbol(&seg.name, &row.class_sym)).or_default().push(row.op.as_str());
                    } else {
                        known_classes.insert(row.class_sym.as_str());
                        op_classes.entry(row.op.as_str()).or_default().insert(row.class_sym.as_str());
                    }
                }
            }
        }
        for (_, builtin) in OPERATOR_CLASS_OPS { known_classes.insert(builtin); }
        // Canonical designation order so changing a module's dependency count never perturbs `context`.
        designations.sort_unstable();
        for (op, method_sym, class_sym, class_mod) in designations {
            field(context, op.as_bytes());
            field(context, method_sym.as_bytes());
            field(context, class_sym.as_bytes());
            field(context, class_mod.as_bytes());
        }
        let found = Self {
            view,
            slots,
            inst_by_class,
            class_hash_cache: RefCell::new(HashMap::default()),
            table_hash_cache: RefCell::new(HashMap::default()),
            class_decl_mods,
            known_classes,
            nominal_types,
            reducible_heads,
            reducible_type_aliases,
            rigid_heads,
            deps_of,
            notations,
            op_classes,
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
            let mut visited = vec![0u8; arena.nodes().len()];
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

    /// Most modules use the instances of a few classes. Compute and cache on demand.
    fn class_hash(&self, class: &str) -> Option<Hash> {
        if let Some(&cached) = self.class_hash_cache.borrow().get(class) {
            return cached;
        }
        let found = self.inst_by_class.get(class).map(|list| {
            let mut rows = RegistryDelta::default();
            let mut bytes = Vec::with_capacity(list.len() * 64);
            for &(seg, inst_idx) in list {
                let row = &seg.registry_delta.instances[inst_idx];
                let local = row.decl_id as usize - seg.import_count();
                let sig = &seg.declarations()[local];
                let sym = seg.local_symbol(local);
                // The view uses replay IDs. Take class-local ordinals instead so
                // an earlier unrelated instance cannot perturb a queried class.
                rows.instances.push(InstanceRow { decl_id: rows.instances.len() as u32, ..row.clone() });
                field(&mut bytes, sym.module.as_bytes());
                field(&mut bytes, sym.name.as_bytes());
                bytes.extend(sig.interface);
            }
            digest(&[rows.class_hashes()[class].as_slice(), &bytes].concat())
        });
        self.class_hash_cache.borrow_mut().insert(class.to_owned(), found);
        found
    }

    /// The rows of a table with the names of what they are about. A slot is another number
    /// as soon as a module before it has one more declaration.
    fn table_hash(&self, table: &str) -> Option<Hash> {
        if let Some(&cached) = self.table_hash_cache.borrow().get(table) {
            return cached;
        }
        let rows = self.view.table(table);
        let found = if rows.is_empty() {
            None
        } else {
            let mut bytes = vec![];
            for row in rows {
                let sym = &self.slots[row.decl_id as usize];
                for text in [&row.head, &sym.module, &sym.name] { field(&mut bytes, text.as_bytes()) }
                bytes.extend(row.priority.to_le_bytes());
                bytes.extend(row.payload_hash);
            }
            Some(digest(&bytes))
        };
        self.table_hash_cache.borrow_mut().insert(table.to_owned(), found);
        found
    }

    /// Build `InstInfo` descriptors for one queried class from pre-extracted segment binders.
    fn build_class_instances(&self, list: &[(&'a Segment, usize)]) -> Vec<InstInfo<'a>> {
        let mut out = Vec::with_capacity(list.len());
        for &(seg, inst_idx) in list {
            let row = &seg.registry_delta.instances[inst_idx];
            let mut must_prereqs = Vec::new();
            let mut may_prereqs = Vec::new();
            let mut may_any = false;
            if let Some(binders) = seg.raw_instance_binders(inst_idx) {
                for b in binders {
                    match b.head {
                        Some(head) => {
                            if b.is_must {
                                if self.reducible_heads.contains(head) {
                                    may_any = true;
                                } else {
                                    must_prereqs.push((head, b.same_arg));
                                    may_prereqs.push((head, b.same_arg));
                                }
                            } else if self.known_classes.contains(head) {
                                may_prereqs.push((head, b.same_arg));
                            }
                        }
                        None => {
                            if b.is_must { may_any = true; }
                        }
                    }
                }
            } else {
                may_any = true;
            }
            out.push(InstInfo {
                owner: seg.name.as_str(),
                heads: &row.heads,
                must_prereqs,
                may_prereqs,
                may_any,
            });
        }
        out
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
        let mut class_mods: Vec<&'a str> = Vec::new();
        let mut class_instances: HashMap<&str, Vec<InstInfo<'a>>> =
            HashMap::with_capacity_and_hasher(reads.classes.len(), Default::default());
        let mut rigid_in_reads: Vec<&str> = Vec::new();
        {
            let mut seen_rigid: HashSet<&str> = HashSet::default();
            for class in &reads.classes {
                if let Some(list) = self.inst_by_class.get(class.as_str()) {
                    for &(seg, _) in list {
                        class_mods.push(seg.name.as_str());
                    }
                    let insts = self.build_class_instances(list);
                    for inst in &insts {
                        if let Some(h) = inst.heads.first()
                            && h != "_"
                            && self.is_rigid_head(h)
                            && seen_rigid.insert(h.as_str())
                        {
                            rigid_in_reads.push(h.as_str());
                        }
                    }
                    class_instances.insert(class.as_str(), insts);
                }
            }
        }
        class_mods.sort_unstable();
        class_mods.dedup();

        // Collect loaded notations early so all participating modules are indexed densely.
        let mut mod_names: Vec<&'a str> = class_mods.clone();
        let mut op_groups: BTreeMap<&str, Vec<&'a str>> = BTreeMap::new();
        for &slot in loaded {
            let sym = &self.slots[slot as usize];
            if sym.module == "#tactics" { continue }
            if let Some(ops) = self.notations.get(sym) {
                mod_names.push(sym.module.as_str());
                for &op in ops {
                    op_groups.entry(op).or_default().push(sym.module.as_str());
                }
            }
        }
        mod_names.sort_unstable();
        mod_names.dedup();
        let num_mods = mod_names.len();
        if num_mods == 0 {
            return (Vec::new(), Vec::new());
        }
        let words = num_mods.div_ceil(64);
        let mut mod_id: HashMap<&'a str, usize> =
            HashMap::with_capacity_and_hasher(num_mods, Default::default());
        for (i, &m) in mod_names.iter().enumerate() {
            mod_id.insert(m, i);
        }
        let mut all_class_bits = vec![0u64; words];
        for &m in &class_mods {
            let id = mod_id[m];
            all_class_bits[id / 64] |= 1u64 << (id % 64);
        }
        let mut pair_bits = vec![0u64; num_mods * words];

        // Collect all competing `(c1, i, c2, j, target)` instance pairs.
        // When both instances have wildcard/non-rigid heads, partition the goal's head
        // into `WildOnly` (abstract type variable) plus each concrete rigid head present
        // in `reads.classes`, so disjoint types (e.g. `Nat` vs `Rat` or `List`) never mix.
        let mut competing: Vec<(&str, usize, &str, usize, Target<'_>)> = Vec::new();

        // 1. Within a single searched class: competing compatible instances.
        for class in &reads.classes {
            let Some(insts) = class_instances.get(class.as_str()) else { continue };
            for i in 0..insts.len() {
                for j in i + 1..insts.len() {
                    if self.heads_compat(insts[i].heads, insts[j].heads) {
                        if let Some(h) = self.unified_head(insts[i].heads, insts[j].heads) {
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
        for (&op, classes) in &self.op_classes {
            for &c in classes {
                if class_instances.contains_key(c) {
                    by_op.entry(op).or_default().push(c);
                }
            }
        }
        for (builtin_op, builtin_class) in OPERATOR_CLASS_OPS {
            if class_instances.contains_key(builtin_class) {
                let list = by_op.entry(builtin_op).or_default();
                if !list.contains(&builtin_class) { list.push(builtin_class); }
            }
        }
        for classes in by_op.values() {
            for i in 0..classes.len() {
                for j in i + 1..classes.len() {
                    let (Some(a), Some(b)) = (class_instances.get(classes[i]), class_instances.get(classes[j])) else { continue };
                    for (ia, inst_a) in a.iter().enumerate() {
                        for (ib, inst_b) in b.iter().enumerate() {
                            let compat = match (inst_a.heads.first(), inst_b.heads.first()) {
                                (Some(x), Some(y)) => self.head_compat(x, y),
                                _ => true,
                            };
                            if compat {
                                if let Some(h) = self.unified_head(inst_a.heads, inst_b.heads) {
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
                let (Some(a), Some(b)) = (class_instances.get(rel_classes[i]), class_instances.get(rel_classes[j])) else { continue };
                for (ia, inst_a) in a.iter().enumerate() {
                    for (ib, inst_b) in b.iter().enumerate() {
                        let compat = match (inst_a.heads.first(), inst_b.heads.first()) {
                            (Some(x), Some(y)) => self.head_compat(x, y),
                            _ => true,
                        };
                        if compat {
                            if let Some(h) = self.unified_head(inst_a.heads, inst_b.heads) {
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
        let mut notation_vs_class: Vec<(Vec<usize>, &str)> = Vec::new();
        for (op, mut not_mods) in op_groups {
            not_mods.sort_unstable();
            not_mods.dedup();
            let not_ids: Vec<usize> = not_mods.iter().map(|&m| mod_id[m]).collect();
            for i in 0..not_ids.len() {
                let a = not_ids[i];
                for &b in &not_ids[i + 1..] {
                    pair_bits[a * words + b / 64] |= 1u64 << (b % 64);
                }
            }
            let mut op_cls: Vec<&str> = Vec::new();
            if let Some(classes) = self.op_classes.get(op) {
                for &c in classes {
                    if class_instances.contains_key(c) {
                        op_cls.push(c);
                    }
                }
            }
            for (builtin_op, builtin_class) in OPERATOR_CLASS_OPS {
                if builtin_op == op && class_instances.contains_key(builtin_class)
                    && !op_cls.contains(&builtin_class)
                {
                    op_cls.push(builtin_class);
                }
            }
            for c in op_cls {
                notation_vs_class.push((not_ids.clone(), c));
            }
        }

        // Solve least fixed point for per-(class, target) liveness and reachable modules
        // over dense query IDs and flat `u64` bitsets.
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
            let mut q_index: HashMap<(&str, Target<'_>), usize> = HashMap::default();
            let mut stack: Vec<(&str, Target<'_>)> = Vec::new();
            fn add_query<'q>(
                q: (&'q str, Target<'q>),
                queries: &mut Vec<(&'q str, Target<'q>)>,
                q_index: &mut HashMap<(&'q str, Target<'q>), usize>,
                stack: &mut Vec<(&'q str, Target<'q>)>,
            ) {
                let id = queries.len();
                if let std::collections::hash_map::Entry::Vacant(e) = q_index.entry(q) {
                    e.insert(id);
                    queries.push(q);
                    stack.push(q);
                }
            }
            for &(c1, _, c2, _, t) in &competing {
                add_query((c1, t), &mut queries, &mut q_index, &mut stack);
                add_query((c2, t), &mut queries, &mut q_index, &mut stack);
            }
            for &(_, c) in &notation_vs_class {
                add_query((c, Target::Any), &mut queries, &mut q_index, &mut stack);
            }
            while let Some((c, t)) = stack.pop() {
                let Some(insts) = class_instances.get(c) else { continue };
                for inst in insts {
                    if !self.matches_target(inst, t) { continue }
                    for &(dep, same) in inst.must_prereqs.iter().chain(&inst.may_prereqs) {
                        let sub = if same { t } else { Target::Any };
                        add_query((dep, sub), &mut queries, &mut q_index, &mut stack);
                    }
                }
            }

            let num_q = queries.len();
            let mut q_alive: Vec<bool> = queries
                .iter()
                .map(|&(c, t)| reads.classes.contains(c) && has_local_hyp(c, t))
                .collect();
            let mut q_bits = vec![0u64; num_q * words];

            struct Rule {
                qid: usize,
                owner_word: usize,
                owner_bit: u64,
                may_any: bool,
                must_start: usize,
                must_len: usize,
                may_start: usize,
                may_len: usize,
            }
            let mut rules: Vec<Rule> = Vec::new();
            let mut must_pool: Vec<usize> = Vec::new();
            let mut may_pool: Vec<usize> = Vec::new();
            for (qid, &(c, t)) in queries.iter().enumerate() {
                let Some(insts) = class_instances.get(c) else { continue };
                for inst in insts {
                    if !self.matches_target(inst, t) { continue }
                    let owner_id = mod_id[inst.owner];
                    let must_start = must_pool.len();
                    for &(dep, same) in &inst.must_prereqs {
                        let sub = if same { t } else { Target::Any };
                        must_pool.push(q_index[&(dep, sub)]);
                    }
                    let must_len = must_pool.len() - must_start;
                    let may_start = may_pool.len();
                    for &(dep, same) in &inst.may_prereqs {
                        let sub = if same { t } else { Target::Any };
                        may_pool.push(q_index[&(dep, sub)]);
                    }
                    let may_len = may_pool.len() - may_start;
                    rules.push(Rule {
                        qid,
                        owner_word: owner_id / 64,
                        owner_bit: 1u64 << (owner_id % 64),
                        may_any: inst.may_any,
                        must_start,
                        must_len,
                        may_start,
                        may_len,
                    });
                }
            }

            loop {
                let mut changed = false;
                for r in &rules {
                    let alive = must_pool[r.must_start..r.must_start + r.must_len]
                        .iter()
                        .all(|&dq| q_alive[dq]);
                    if !alive { continue }
                    if !q_alive[r.qid] {
                        q_alive[r.qid] = true;
                        changed = true;
                    }
                    let base = r.qid * words;
                    let prev = q_bits[base + r.owner_word];
                    if (prev & r.owner_bit) == 0 {
                        q_bits[base + r.owner_word] = prev | r.owner_bit;
                        changed = true;
                    }
                    for &dq in &may_pool[r.may_start..r.may_start + r.may_len] {
                        if q_alive[dq] {
                            let dbase = dq * words;
                            for w in 0..words {
                                let v = q_bits[dbase + w];
                                let cur = q_bits[base + w];
                                if (cur | v) != cur {
                                    q_bits[base + w] = cur | v;
                                    changed = true;
                                }
                            }
                        }
                    }
                    if r.may_any {
                        for w in 0..words {
                            let v = all_class_bits[w];
                            let cur = q_bits[base + w];
                            if (cur | v) != cur {
                                q_bits[base + w] = cur | v;
                                changed = true;
                            }
                        }
                    }
                }
                if !changed { break }
            }

            // Cache reachability bitsets per `(class, inst_idx, target)` and union
            // competing partners per left-hand instance so `m1 × (∪ m2)` runs once.
            struct ReachState<'q, 'm, 'a> {
                cache: HashMap<(&'q str, usize, Target<'q>), Option<usize>>,
                pool: Vec<u64>,
                num_alive: usize,
                words: usize,
                class_instances: &'m HashMap<&'q str, Vec<InstInfo<'a>>>,
                q_index: &'m HashMap<(&'q str, Target<'q>), usize>,
                q_alive: &'m [bool],
                q_bits: &'m [u64],
                mod_id: &'m HashMap<&'a str, usize>,
                all_class_bits: &'m [u64],
            }
            impl<'q, 'a: 'q> ReachState<'q, '_, 'a> {
                fn get(&mut self, c: &'q str, i: usize, t: Target<'q>) -> Option<usize> {
                    if let Some(&cached) = self.cache.get(&(c, i, t)) {
                        return cached;
                    }
                    let inst = &self.class_instances[c][i];
                    let alive = inst.must_prereqs.iter().all(|&(dep, same)| {
                        let sub = if same { t } else { Target::Any };
                        self.q_index.get(&(dep, sub)).is_some_and(|&dq| self.q_alive[dq])
                    });
                    let res = if !alive {
                        None
                    } else {
                        let slot = self.num_alive;
                        self.num_alive += 1;
                        let base = self.pool.len();
                        self.pool.resize(base + self.words, 0);
                        let owner_id = self.mod_id[inst.owner];
                        self.pool[base + owner_id / 64] |= 1u64 << (owner_id % 64);
                        for &(dep, same) in &inst.may_prereqs {
                            let sub = if same { t } else { Target::Any };
                            if let Some(&dq) = self.q_index.get(&(dep, sub)) && self.q_alive[dq] {
                                let dbase = dq * self.words;
                                for w in 0..self.words {
                                    self.pool[base + w] |= self.q_bits[dbase + w];
                                }
                            }
                        }
                        if inst.may_any {
                            for w in 0..self.words {
                                self.pool[base + w] |= self.all_class_bits[w];
                            }
                        }
                        Some(slot)
                    };
                    self.cache.insert((c, i, t), res);
                    res
                }
            }
            let mut reach = ReachState {
                cache: HashMap::default(),
                pool: Vec::new(),
                num_alive: 0,
                words,
                class_instances: &class_instances,
                q_index: &q_index,
                q_alive: &q_alive,
                q_bits: &q_bits,
                mod_id: &mod_id,
                all_class_bits: &all_class_bits,
            };

            let mut alive_pairs: Vec<(usize, usize)> = Vec::with_capacity(competing.len());
            for &(c1, i1, c2, i2, t) in &competing {
                if let (Some(k1), Some(k2)) = (reach.get(c1, i1, t), reach.get(c2, i2, t)) {
                    alive_pairs.push((k1, k2));
                }
            }
            let num_alive = reach.num_alive;
            let reach_pool = reach.pool;
            if !alive_pairs.is_empty() {
                let mut partner_bits = vec![0u64; num_alive * words];
                for &(k1, k2) in &alive_pairs {
                    let pbase = k1 * words;
                    let rbase = k2 * words;
                    for w in 0..words {
                        partner_bits[pbase + w] |= reach_pool[rbase + w];
                    }
                }
                for k1 in 0..num_alive {
                    let pbase = k1 * words;
                    if partner_bits[pbase..pbase + words].iter().all(|&w| w == 0) {
                        continue;
                    }
                    let rbase = k1 * words;
                    for w1 in 0..words {
                        let mut bits = reach_pool[rbase + w1];
                        while bits != 0 {
                            let a = w1 * 64 + bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            let row = a * words;
                            for w2 in 0..words {
                                pair_bits[row + w2] |= partner_bits[pbase + w2];
                            }
                        }
                    }
                }
            }

            for (not_ids, c) in &notation_vs_class {
                if let Some(&qid) = q_index.get(&(*c, Target::Any)) && q_alive[qid] {
                    let cbase = qid * words;
                    for &a in not_ids {
                        let row = a * words;
                        for w in 0..words {
                            pair_bits[row + w] |= q_bits[cbase + w];
                        }
                    }
                }
            }
        }

        // Symmetrize `(a, b)` into `(min, max)` and emit in sorted lexicographical order.
        for a in 0..num_mods {
            for w in 0..words {
                let mut bits = pair_bits[a * words + w];
                while bits != 0 {
                    let b = w * 64 + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    if b < a {
                        pair_bits[b * words + a / 64] |= 1u64 << (a % 64);
                    }
                }
            }
        }
        let mut pairs = Vec::new();
        for a in 0..num_mods {
            let start_w = (a + 1) / 64;
            for w in start_w..words {
                let mut bits = pair_bits[a * words + w];
                if w == start_w {
                    let shift = (a + 1) % 64;
                    if shift > 0 {
                        bits &= !((1u64 << shift) - 1);
                    }
                }
                while bits != 0 {
                    let b = w * 64 + bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    pairs.push((mod_names[a], mod_names[b]));
                }
            }
        }
        (pairs, mod_names)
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
    /// for loaded modules and searched classes, starting from precomputed `reads_stamp`.
    fn stamp_with_pairs_from(
        &self,
        reads_stamp: &[u8],
        loaded: &[u32],
        age_pairs: &[(&'a str, &'a str)],
        brings_dst: &[&'a str],
    ) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(reads_stamp.len() + 64 + age_pairs.len() * 24);
        bytes.extend_from_slice(reads_stamp);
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
    /// returning `(full_stamp, reads_stamp, age_pairs, brings_dst)` for reuse.
    #[allow(clippy::type_complexity)]
    pub fn stamp_with_brings(
        &self,
        reads: &RegistryReads,
        loaded: &[u32],
        local_hyps: Option<&[String]>,
    ) -> (Vec<u8>, Vec<u8>, Vec<(&'a str, &'a str)>, Vec<&'a str>) {
        let (age_pairs, brings_dst) = self.age_pairs_and_brings(reads, loaded, local_hyps);
        let reads_stamp = self.stamp(reads);
        let bytes = self.stamp_with_pairs_from(&reads_stamp, loaded, &age_pairs, &brings_dst);
        (bytes, reads_stamp, age_pairs, brings_dst)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn segment_registry_inlined_round_trip_and_missing_default() {
        let dir = std::env::temp_dir().join(format!("k1-reg-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let build = super::super::build(&dir, &[
            ("empty", "axiom x: Nat;"),
            ("with_reg", "axiom x: Nat; register native x;"),
        ]).unwrap();
        let empty = &build.modules["empty"];
        assert_eq!(empty.load_registry().unwrap(), RegistryDelta::default());
        let with_reg = &build.modules["with_reg"];
        assert_eq!(with_reg.load_registry().unwrap(), with_reg.registry_delta);
        assert_eq!(with_reg.registry_delta.entries.len(), 1);
        assert!(!with_reg.path().with_extension("k1r").exists());

        // Corrupting the hot slice containing the inlined delta is rejected cleanly.
        let (path, off, len) = with_reg.hot_slice();
        let path = path.to_path_buf();
        let mut raw = std::fs::read(&path).unwrap();
        raw[(off as usize) + (len as usize) - 1] ^= 0xff;
        std::fs::write(&path, raw).unwrap();
        drop(build);
        let reopened = super::super::build(&dir, &[
            ("empty", "axiom x: Nat;"),
            ("with_reg", "axiom x: Nat; register native x;"),
        ]).unwrap();
        assert_eq!(reopened.checked, BTreeSet::from(["with_reg".into()]));
        assert_eq!(reopened.modules["with_reg"].load_registry().unwrap(), reopened.modules["with_reg"].registry_delta);

        std::fs::remove_dir_all(&dir).unwrap();
    }
}
