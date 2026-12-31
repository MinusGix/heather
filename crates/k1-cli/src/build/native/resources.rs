//! Wires Heather's proved `Native::Resource::Bridge` checker into `heather build`
//! (both standalone executables and object files) whenever any `linear` nominal type
//! or Option B resource signature (`&mut steady`, `split`, `merge`, `pin`, `unpin`,
//! `forward`) is present in the program or its imports.
//!
//! Builds with no linear types or Option B signatures skip this pass completely
//! (zero extra modules loaded, byte-for-byte identical outputs and proofs).
use super::*;
use heather_elab_v2_arena::{ResourceParamMode, ResourceReturnMode, ResourceSig};
use heather_k1::hash::HashMap;
use heather_syntax_v2::{Ast, DeclId, Item, Surface};
use std::collections::{BTreeMap, BTreeSet};

/// AST-level metadata discovered for one `fn` or `extern fn` across non-compiler modules.
#[derive(Clone, Debug)]
pub(super) struct AstFnMeta {
    pub(super) module: String,
    pub(super) resource_sig: Option<ResourceSig>,
    pub(super) params: Vec<AstParamMeta>,
    pub(super) ret_is_unit: bool,
    pub(super) mentions_linear: bool,
    pub(super) mut_owner_param: bool,
}

#[derive(Clone, Debug)]
pub(super) struct AstParamMeta {
    pub(super) name: String,
    pub(super) is_mut: bool,
    pub(super) is_generic: bool,
}

/// All `linear` types and Option B / linear-boundary functions discovered in a build.
#[derive(Clone, Debug, Default)]
pub(super) struct Discovery {
    /// Full canonical paths (`module::scope::Name`) of every `linear struct`/`linear inductive`.
    pub(super) linear_types: BTreeSet<String>,
    /// Short names of `linear` types (for fast AST boundary detection).
    linear_short_names: HashSet<String>,
    /// Full path -> defining module for every `linear` type.
    linear_modules: BTreeMap<String, String>,
    /// Full function path -> AST metadata.
    pub(super) fns: BTreeMap<String, AstFnMeta>,
}

impl Discovery {
    pub(super) fn is_empty(&self) -> bool {
        self.linear_types.is_empty() && !self.fns.values().any(|m| m.resource_sig.is_some())
    }

    /// Whether a reachable callee path should be pinned as a separate `Native::Code::call`
    /// boundary so `by read` does not inline linear primitives or non-steady owner mutations away.
    pub(super) fn is_boundary_fn(&self, path: &str) -> bool {
        if self.is_empty() {
            return false;
        }
        let base = base_fn_path(path);
        // Never pin low-level stdlib list/word primitives that `by read` lowers directly to IR ops.
        if let Some(meta) = self.fns.get(base) {
            if meta.module.starts_with("std::data::list::") {
                return false;
            }
            meta.resource_sig.is_some() || meta.mentions_linear || meta.mut_owner_param
        } else {
            false
        }
    }
}

/// Strip generic arguments / lambda wrappers from a `ReachableCall` or `Called::of` path.
fn base_fn_path(path: &str) -> &str {
    let p = path.split_once(" => ").map_or(path, |(_, rhs)| rhs);
    p.split_once(['<', '(']).map_or(p, |(f, _)| f)
}

fn is_ref_mut(ast: &Ast<'_>, ty: heather_syntax_v2::ExprId) -> bool {
    ast.syntax.iter().any(|s| matches!(s, Surface::BorrowMut(e) if *e == ty))
}

fn is_unit_ret_text(s: &str) -> bool {
    matches!(s.trim(), "" | "Unit" | "()" | "std::core::Unit")
}

/// Discover all `linear` types, Option B resource signatures, and owner-borrowing functions
/// across non-compiler source modules.
pub(super) fn discover(files: &[files::Source]) -> Discovery {
    let mut out = Discovery::default();
    let mut owner_type_tokens: HashSet<String> = HashSet::default();

    fn collect_linear(
        file: &files::Source,
        ast: &Ast<'_>,
        ids: &[DeclId],
        scope: &str,
        out: &mut Discovery,
    ) {
        for &id in ids {
            match &ast[id].kind.item {
                Item::Namespace(n, inner) => {
                    collect_linear(file, ast, inner, &format!("{scope}{}::", ast[n.kind]), out);
                }
                Item::Mutual(inner) => collect_linear(file, ast, inner, scope, out),
                Item::Struct(h, ..) | Item::Inductive(h, ..) if ast.is_linear(id) => {
                    let short = ast[h.name.kind];
                    let qual: String = heather_elab_v2_arena::Module::qualifier(ast, id)
                        .iter()
                        .map(|n| format!("{}::", ast[n.kind]))
                        .collect();
                    let full = format!("{}::{scope}{qual}{short}", file.name);
                    out.linear_types.insert(full.clone());
                    out.linear_short_names.insert(short.to_owned());
                    out.linear_modules.insert(full, file.name.clone());
                }
                _ => {}
            }
        }
    }

    // Pass 1: find all `linear` nominal types and all Option B owner parameter type tokens.
    let mut parsed: Vec<(&files::Source, Ast<'_>)> = Vec::new();
    for file in files.iter().filter(|f| routines::splittable_module(&f.name)) {
        if !["linear", "steady", "merge(", "unpin", "forward", "split(", "pin("]
            .iter()
            .any(|kw| file.text.contains(kw))
        {
            continue;
        }
        let ast = parse_file(&file.text);
        collect_linear(file, &ast, &ast.roots, "", &mut out);
        parsed.push((file, ast));
    }

    // Also inspect Option B annotations to find owner parameter type tokens (e.g. `StandardDisk`, `List<u8>`).
    fn collect_owners(
        file: &files::Source,
        ast: &Ast<'_>,
        ids: &[DeclId],
        owner_tokens: &mut HashSet<String>,
    ) {
        let norm = |sp: heather_syntax_v2::Span| -> String {
            file.text
                .get(sp.start as usize..sp.end as usize)
                .unwrap_or("")
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
        };
        for &id in ids {
            match &ast[id].kind.item {
                Item::Namespace(_, inner) | Item::Mutual(inner) => collect_owners(file, ast, inner, owner_tokens),
                Item::Fn(h, ..) | Item::Axiom(h, _) => {
                    let Some(sig) = ResourceSig::of(ast, id, &h.params) else { continue };
                    let mut owner_param_names: HashSet<&str> = HashSet::default();
                    for (p, mode) in h.params.iter().zip(&sig.params) {
                        match mode {
                            Some(ResourceParamMode::Steady) => {
                                owner_param_names.insert(ast[p.kind.name.kind]);
                            }
                            Some(ResourceParamMode::Merge(parent)) => {
                                owner_param_names.insert(parent.as_str());
                            }
                            _ => {}
                        }
                    }
                    match &sig.ret {
                        Some(ResourceReturnMode::Split(p)) | Some(ResourceReturnMode::Pin(p)) => {
                            owner_param_names.insert(p.as_str());
                        }
                        _ => {}
                    }
                    for p in &h.params {
                        if !p.kind.generic && owner_param_names.contains(ast[p.kind.name.kind]) {
                            let raw = norm(ast[p.kind.ty].span);
                            let stripped = strip_borrow_prefix(&raw);
                            if !stripped.is_empty() {
                                owner_tokens.insert(stripped.to_owned());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    for (file, ast) in &parsed {
        collect_owners(file, ast, &ast.roots, &mut owner_type_tokens);
    }

    if out.linear_types.is_empty() && owner_type_tokens.is_empty() && parsed.is_empty() {
        return out;
    }

    // Pass 2: collect AST metadata for all functions across splittable files when resources exist.
    fn collect_fns(
        file: &files::Source,
        ast: &Ast<'_>,
        ids: &[DeclId],
        scope: &str,
        owner_tokens: &HashSet<String>,
        out: &mut Discovery,
    ) {
        let norm = |sp: heather_syntax_v2::Span| -> String {
            file.text
                .get(sp.start as usize..sp.end as usize)
                .unwrap_or("")
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
        };
        let has_linear_ident = |text: &str, shorts: &HashSet<String>| -> bool {
            text.split(|c: char| !c.is_alphanumeric() && c != '_')
                .any(|tok| shorts.contains(tok))
        };
        for &id in ids {
            match &ast[id].kind.item {
                Item::Namespace(n, inner) => {
                    collect_fns(file, ast, inner, &format!("{scope}{}::", ast[n.kind]), owner_tokens, out);
                }
                Item::Mutual(inner) => collect_fns(file, ast, inner, scope, owner_tokens, out),
                Item::Fn(h, ret, _) => {
                    let qual: String = heather_elab_v2_arena::Module::qualifier(ast, id)
                        .iter()
                        .map(|n| format!("{}::", ast[n.kind]))
                        .collect();
                    let full = format!("{}::{scope}{qual}{}", file.name, ast[h.name.kind]);
                    let resource_sig = ResourceSig::of(ast, id, &h.params);
                    let ret_text = norm(ast[*ret].span);
                    let ret_is_unit = matches!(ast[*ret].kind, heather_syntax_v2::Expr::Hole(_))
                        || is_unit_ret_text(&ret_text);
                    let mut mentions_linear = has_linear_ident(&ret_text, &out.linear_short_names);
                    let mut mut_owner_param = false;
                    let mut params = Vec::with_capacity(h.params.len());
                    for p in &h.params {
                        let is_mut = is_ref_mut(ast, p.kind.ty);
                        let ty_text = norm(ast[p.kind.ty].span);
                        if has_linear_ident(&ty_text, &out.linear_short_names) {
                            mentions_linear = true;
                        }
                        if is_mut {
                            let stripped = strip_borrow_prefix(&ty_text);
                            if owner_tokens.contains(stripped) {
                                mut_owner_param = true;
                            }
                        }
                        params.push(AstParamMeta {
                            name: ast[p.kind.name.kind].to_owned(),
                            is_mut,
                            is_generic: p.kind.generic,
                        });
                    }
                    out.fns.insert(
                        full,
                        AstFnMeta {
                            module: file.name.clone(),
                            resource_sig,
                            params,
                            ret_is_unit,
                            mentions_linear,
                            mut_owner_param,
                        },
                    );
                }
                _ => {}
            }
        }
    }

    // Only parse all splittable files when at least one linear type or Option B signature exists.
    let mut any_sig = !out.linear_types.is_empty();
    if !any_sig {
        for (file, ast) in &parsed {
            collect_fns(file, ast, &ast.roots, "", &owner_type_tokens, &mut out);
        }
        any_sig = out.fns.values().any(|m| m.resource_sig.is_some());
        if !any_sig {
            out.fns.clear();
            return out;
        }
    }

    for file in files.iter().filter(|f| routines::splittable_module(&f.name)) {
        let ast = parse_file(&file.text);
        collect_fns(file, &ast, &ast.roots, "", &owner_type_tokens, &mut out);
    }
    out
}

fn strip_borrow_prefix(s: &str) -> &str {
    let s = s.trim();
    let s = s.strip_prefix("&mut").map_or(s, str::trim_start);
    let s = s.strip_prefix("steady").map_or(s, str::trim_start);
    s.trim()
}

// ## Type & signature analysis on elaborated `NativeCode` terms

/// Canonical key identifying an owner or linear type from its elaborated K1 `Expr`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum TypeKey {
    /// Nominal family identified by `module::name`.
    Nominal(String),
    /// Buffer type (`List<u8>`, `List<u16>`, `List<u32>`, `List<u64>`).
    Buffer(u32),
}

/// Kind of a linear return wrapper (`T`, `Option<T>`, `Result<T, E>`).
#[derive(Clone, Debug)]
enum LinearShape {
    /// Directly a linear nominal type `T`.
    Direct(TypeKey),
    /// `Option<T>` (`None = false`, `Some(T) = true`).
    Option(TypeKey),
    /// `Result<T, E>` (`Ok(T) = false`, `Err(E) = true`).
    Result(TypeKey),
}

impl LinearShape {
    fn inner_key(&self) -> &TypeKey {
        match self {
            Self::Direct(k) | Self::Option(k) | Self::Result(k) => k,
        }
    }
}

/// Extracted `Native::Passing` layout for one compiled routine.
struct PassingInfo {
    params: Vec<PassingParam>,
    ret_ty: Expr,
    way_lens: Vec<usize>,
    way_tys: Vec<Vec<Expr>>,
    total_param_regs: usize,
}

struct PassingParam {
    ty: Expr,
    reg_start: usize,
    reg_count: usize,
    erased: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RParamMode {
    Plain,
    Borrow { tag: usize, reads: bool, steady: bool },
    Consume { tag: usize },
    MergeInto { parent_reg: usize, tag: usize },
    Unpin { tag: usize },
    Forward { tag: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum RReturnMode {
    Plain,
    Fresh { tag: usize },
    SplitFrom { parent_reg: usize, tag: usize },
    PinOf { target_reg: usize, tag: usize },
    Forwarded { param_reg: usize },
}

#[derive(Clone, Debug)]
enum ReturnSlotMeta {
    Plain,
    /// Updated `&mut` owner parameter returning in a plain register; carries caller origin of `arg_reg`.
    OwnerBack { arg_reg: usize },
    /// Direct linear value (from `fresh`, `split`, `pin`, or `forwarded`).
    Linear {
        tag: usize,
        parent_arg: Option<usize>,
        pin_arg: Option<usize>,
        forwarded_arg: Option<usize>,
    },
    /// `Kept` 2-constructor linear sum (`Option<L>` or `Result<L, E>`) whose tag lives in this slot
    /// and whose inner linear payload anchor lives at `slot + payload_offset`.
    KeptSum {
        sum_tag: usize,
        inner_tag: usize,
        payload_offset: usize,
        payload_on_true: bool,
        parent_arg: Option<usize>,
        pin_arg: Option<usize>,
        forwarded_arg: Option<usize>,
    },
}

#[derive(Clone, Debug)]
struct RoutineSigInfo {
    routine_num: u64,
    param_modes: Vec<RParamMode>,
    ways: Vec<Vec<RReturnMode>>,
    way_meta: Vec<Vec<ReturnSlotMeta>>,
    /// Whether this signature is non-trivial (at least one non-plain param or return mode).
    non_trivial: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum OriginKind {
    Reg(usize),
    #[allow(dead_code)]
    Local(usize),
    Forwarded(usize),
}

impl OriginKind {
    fn written(self) -> String {
        match self {
            Self::Reg(r) => format!("Native::Resource::Origin::reg({r})"),
            Self::Local(j) => format!("Native::Resource::Origin::local({j})"),
            Self::Forwarded(p) => format!("Native::Resource::Origin::forwarded({p})"),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ObVal {
    tag: usize,
    deps: Vec<OriginKind>,
    pins: Vec<OriginKind>,
}

impl ObVal {
    fn written(&self) -> String {
        let deps = self.deps.iter().map(|o| o.written()).collect::<Vec<_>>().join(", ");
        let pins = self.pins.iter().map(|o| o.written()).collect::<Vec<_>>().join(", ");
        format!("Native::Resource::Obligation::mk({}, [{deps}], [{pins}])", self.tag)
    }
}

#[derive(Clone, Debug)]
enum OpVal {
    Pack {
        dst: usize,
        srcs: Vec<usize>,
        tag: usize,
        extra_deps: Vec<OriginKind>,
        extra_pins: Vec<OriginKind>,
    },
    Unpack {
        src: usize,
        dsts: Vec<(usize, ObVal)>,
    },
}

impl OpVal {
    fn written(&self) -> String {
        match self {
            Self::Pack { dst, srcs, tag, extra_deps, extra_pins } => {
                let srcs_s = srcs.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
                let deps_s = extra_deps.iter().map(|o| o.written()).collect::<Vec<_>>().join(", ");
                let pins_s = extra_pins.iter().map(|o| o.written()).collect::<Vec<_>>().join(", ");
                format!("Native::Resource::Op::pack({dst}, [{srcs_s}], {tag}, [{deps_s}], [{pins_s}])")
            }
            Self::Unpack { src, dsts } => {
                let dsts_s = dsts
                    .iter()
                    .map(|(r, ob)| format!("Native::Resource::UnpackDst::mk({r}, {})", ob.written()))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("Native::Resource::Op::unpack({src}, [{dsts_s}])")
            }
        }
    }
}

#[derive(Clone, Debug)]
struct BuiltSpec {
    display_name: String,
    part_expr: String,
    sig: RoutineSigInfo,
    reg_bound: usize,
    arg_origins: BTreeMap<(usize, usize), OriginKind>,
    linear_joins: BTreeMap<usize, Vec<bool>>,
    ops_at: BTreeMap<usize, OpVal>,
    branches_at: BTreeMap<usize, (OpVal, OpVal)>,
    jumps_at: BTreeMap<usize, OpVal>,
}

/// Inspect a `heather_k1::Expr` head constant and arguments.
fn expr_head<'a>(trial: &'a Elaborated<'a>, e: &Expr) -> Option<(u32, &'a str, &'a str, Vec<Expr>)> {
    let (head, args) = e.spine();
    let Node::Const(id, _) = &**head else { return None };
    let sym = trial.import(*id)?;
    Some((*id, sym.module.as_str(), sym.name.as_str(), args))
}

fn parse_list_exprs(trial: &Elaborated<'_>, mut e: Expr) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    loop {
        let (_, _, name, args) = expr_head(trial, &e)?;
        if name == "Nil" || name == "List::Nil" {
            return Some(out);
        }
        let [_, head, tail] = &args[..] else { return None };
        out.push(head.clone());
        e = tail.clone();
    }
}

fn nat_lit(e: &Expr) -> Option<usize> {
    match &**e {
        Node::NatLit(n) => usize::try_from(*n).ok(),
        Node::Zero => Some(0),
        Node::Succ(inner) => nat_lit(inner).map(|k| k + 1),
        _ => None,
    }
}

fn parse_place_num(e: &Expr) -> Option<usize> {
    // `Native::Place::mk(ts, t, n, ok)`
    let (_, args) = e.spine();
    nat_lit(args.get(2)?)
}

fn parse_places(trial: &Elaborated<'_>, mut e: Expr) -> Option<Vec<usize>> {
    let mut out = Vec::new();
    loop {
        match &*e {
            Node::Triv(_) => return Some(out),
            _ => {
                let (_, _, name, args) = expr_head(trial, &e)?;
                if name.ends_with("Pair::mk") {
                    // Pair::mk(A, B, fst, snd)
                    let fst = args.get(2)?;
                    let snd = args.get(3)?;
                    out.push(parse_place_num(fst)?);
                    e = snd.clone();
                } else if name == "Unit::mk" {
                    return Some(out);
                } else {
                    return None;
                }
            }
        }
    }
}

fn parse_in_index(trial: &Elaborated<'_>, mut e: Expr) -> Option<usize> {
    let mut idx = 0;
    loop {
        let (_, _, name, args) = expr_head(trial, &e)?;
        match name.rsplit("::").next()? {
            "here" => return Some(idx),
            "there" => {
                idx += 1;
                e = args.get(4)?.clone();
            }
            _ => return None,
        }
    }
}

fn parse_routes(trial: &Elaborated<'_>, mut e: Expr) -> Option<Vec<usize>> {
    let mut out = Vec::new();
    loop {
        match &*e {
            Node::Triv(_) => return Some(out),
            _ => {
                let (_, _, name, args) = expr_head(trial, &e)?;
                if name.ends_with("Pair::mk") {
                    let fst = args.get(2)?;
                    let snd = args.get(3)?;
                    out.push(parse_in_index(trial, fst.clone())?);
                    e = snd.clone();
                } else if name == "Unit::mk" {
                    return Some(out);
                } else {
                    return None;
                }
            }
        }
    }
}

/// Extract `(PassingInfo, code_expr)` from a `NativeCode` or `NativeCodeOn` body,
/// WHNF-reducing wrappers such as `NativeCode::forward_given` (`open`, `read_into`, `close`).
fn parse_passing(
    trial: &Elaborated<'_>,
    arena: &mut k1_arena::Arena,
    body: &Expr,
) -> Option<(PassingInfo, Expr)> {
    let body_whnf = eval_whnf_in(arena, &[], body).unwrap_or_else(|| body.clone());
    let (_, parts) = body_whnf.spine();
    let mut how = parts.get(3)?.clone();
    let code_expr = parts.get(CODE)?.clone();
    let mut ctx: Vec<Expr> = Vec::new();
    let mut params = Vec::new();
    let mut reg_offset = 0usize;
    loop {
        how = eval_whnf_in(arena, &ctx, &how).unwrap_or(how);
        let (_, _, name, args) = expr_head(trial, &how)?;
        let rest = match name.rsplit("::").next()? {
            "takes" => {
                let ty = args.first()?.clone();
                let us = eval_list_exprs_in(trial, arena, &ctx, args.get(1)?.clone())?;
                let count = us.len();
                params.push(PassingParam { ty, reg_start: reg_offset, reg_count: count, erased: false });
                reg_offset += count;
                args.get(6)?
            }
            "knows" => {
                let ty = args.first()?.clone();
                params.push(PassingParam { ty, reg_start: reg_offset, reg_count: 0, erased: true });
                args.get(4)?
            }
            "gives" => {
                let ret_ty = args.first()?.clone();
                let ways = eval_list_exprs_in(trial, arena, &ctx, args.get(1)?.clone())?;
                let mut way_lens = Vec::with_capacity(ways.len());
                let mut way_tys = Vec::with_capacity(ways.len());
                for w in ways {
                    let tys = eval_list_exprs_in(trial, arena, &ctx, w)?;
                    way_lens.push(tys.len());
                    way_tys.push(tys);
                }
                return Some((
                    PassingInfo { params, ret_ty, way_lens, way_tys, total_param_regs: reg_offset },
                    code_expr,
                ));
            }
            _ => return None,
        };
        let rest_whnf = eval_whnf_in(arena, &ctx, rest).unwrap_or_else(|| rest.clone());
        let Node::Lam(dom, inner) = &*rest_whnf else { return None };
        ctx.push(dom.clone());
        how = inner.clone();
    }
}

/// Unfold simple non-parametric type aliases (such as `Text -> List<u8>`) via `imported_value`.
fn unfold_type(trial: &mut Elaborated<'_>, mut ty: Expr) -> Expr {
    for _ in 0..8 {
        if let Node::Const(id, _) = &*ty
            && trial.module().is_linear_family(*id)
        {
            return ty;
        }
        if let Some((id, _, _, args)) = expr_head(trial, &ty)
            && args.is_empty()
            && let Ok(val) = trial.imported_value(id, &mut Fuel::new(100_000))
            && val != ty
        {
            // Keep nominal types (`Inductive`/`Struct`) intact; `imported_value` only succeeds on `Def` aliases.
            ty = val;
            continue;
        }
        break;
    }
    ty
}

/// Classify a K1 type expression into a `TypeKey` if it is a nominal family or word buffer (`List<uN>`).
fn type_key_of(trial: &mut Elaborated<'_>, ty: &Expr) -> Option<TypeKey> {
    let ty = unfold_type(trial, ty.clone());
    let (_, module, name, args) = expr_head(trial, &ty)?;
    let is_list = name == "List" && args.len() == 1;
    let nominal = format!("{module}::{name}");
    if is_list {
        let elem = unfold_type(trial, args[0].clone());
        let (_, _, ename, eargs) = expr_head(trial, &elem)?;
        if ename == "BitVec" && eargs.len() == 1 && let Some(bits) = nat_lit(&eargs[0]) {
            return Some(TypeKey::Buffer(bits as u32));
        }
        let bits = match ename {
            "u8" => Some(8),
            "u16" => Some(16),
            "u32" => Some(32),
            "u64" => Some(64),
            _ => None,
        };
        if let Some(b) = bits {
            return Some(TypeKey::Buffer(b));
        }
    }
    Some(TypeKey::Nominal(nominal))
}

/// Check whether `ty` is a `linear` nominal type, `Option<Linear>`, or `Result<Linear, E>`.
fn linear_shape_of(
    trial: &mut Elaborated<'_>,
    linear_types: &BTreeSet<String>,
    ty: &Expr,
) -> Option<LinearShape> {
    let ty = unfold_type(trial, ty.clone());
    let (id, module, name, args) = expr_head(trial, &ty)?;
    let nominal = format!("{module}::{name}");
    let is_option = name == "Option" && args.len() == 1;
    let is_result = name == "Result" && args.len() == 2;
    if trial.module().is_linear_family(id) || linear_types.contains(&nominal) {
        return Some(LinearShape::Direct(TypeKey::Nominal(nominal)));
    }
    if is_option && let Some(LinearShape::Direct(k)) = linear_shape_of(trial, linear_types, &args[0]) {
        return Some(LinearShape::Option(k));
    }
    if is_result && let Some(LinearShape::Direct(k)) = linear_shape_of(trial, linear_types, &args[0]) {
        return Some(LinearShape::Result(k));
    }
    None
}

/// Strip outer `Pair` wrappers to extract the `Answer` type when `ret_is_unit == false` and there are `&mut` params.
fn extract_answer_type(trial: &mut Elaborated<'_>, ret_ty: &Expr, has_mut_params: bool, ret_is_unit: bool) -> Option<Expr> {
    if ret_is_unit {
        return None;
    }
    if !has_mut_params {
        return Some(ret_ty.clone());
    }
    let ty = unfold_type(trial, ret_ty.clone());
    let (_, _, name, args) = expr_head(trial, &ty)?;
    if name == "Pair" && args.len() == 2 {
        Some(args[0].clone())
    } else {
        Some(ty)
    }
}

/// Tag registry assigning deterministic positive `Nat` tags to owner types, linear types,
/// and `Option<L>` / `Result<L, E>` packed sum wrappers.
#[derive(Default)]
struct TagTable {
    owner_tags: BTreeMap<TypeKey, usize>,
    linear_tags: BTreeMap<TypeKey, usize>,
    option_tags: BTreeMap<TypeKey, usize>,
    result_tags: BTreeMap<TypeKey, usize>,
    multi_sum_tags: BTreeMap<(Vec<(usize, usize)>, bool), usize>,
    next_tag: usize,
}

impl TagTable {
    fn new() -> Self {
        Self { next_tag: 1, ..Self::default() }
    }

    fn alloc(&mut self) -> usize {
        let t = self.next_tag;
        self.next_tag += 1;
        t
    }

    fn register_owner(&mut self, key: TypeKey) -> usize {
        // Unify `StandardDisk`, `LineDisk`, and `LinuxDisk` under the same disk owner tag
        // so `program.rs`'s `start` wrapper (`LinuxDisk`) matches `StandardDisk::open_fd`/`close_fd`.
        let canon = canonical_owner_key(key);
        if let Some(&t) = self.owner_tags.get(&canon) {
            return t;
        }
        let t = self.alloc();
        self.owner_tags.insert(canon, t);
        t
    }

    fn owner_tag(&self, key: &TypeKey) -> Option<usize> {
        let canon = canonical_owner_key(key.clone());
        self.owner_tags.get(&canon).copied()
    }

    fn register_linear(&mut self, key: TypeKey) -> usize {
        if let Some(&t) = self.linear_tags.get(&key) {
            return t;
        }
        let t = self.alloc();
        self.linear_tags.insert(key, t);
        t
    }

    fn register_option(&mut self, key: TypeKey) -> usize {
        let _ = self.register_linear(key.clone());
        if let Some(&t) = self.option_tags.get(&key) {
            return t;
        }
        let t = self.alloc();
        self.option_tags.insert(key, t);
        t
    }

    fn register_result(&mut self, key: TypeKey) -> usize {
        let _ = self.register_linear(key.clone());
        if let Some(&t) = self.result_tags.get(&key) {
            return t;
        }
        let t = self.alloc();
        self.result_tags.insert(key, t);
        t
    }

    fn register_multi_sum(&mut self, shape: Vec<(usize, usize)>, payload_on_true: bool) -> usize {
        let key = (shape, payload_on_true);
        if let Some(&t) = self.multi_sum_tags.get(&key) {
            return t;
        }
        let t = self.alloc();
        self.multi_sum_tags.insert(key, t);
        t
    }
}

fn canonical_owner_key(key: TypeKey) -> TypeKey {
    match &key {
        TypeKey::Nominal(s)
            if matches!(
                s.as_str(),
                "std::world::disk::StandardDisk"
                    | "std::world::disk::LinuxDisk"
                    | "std::world::line_disk::LineDisk"
            ) =>
        {
            TypeKey::Nominal("std::world::disk::StandardDisk".to_owned())
        }
        _ => key,
    }
}

/// One routine loaded for resource analysis.
struct LoadedRoutine {
    display_name: String,
    fn_path: String,
    part_expr: String,
    routine_num: u64,
    is_export: bool,
    code_expr: Expr,
    passing: PassingInfo,
    direct_callees: Vec<u64>,
}

/// Run `Native::Resource::Bridge::check_many_outcome` on all checked routines in the build.
/// Returns `Ok(())` and stores kernel-checked `proof.hthr` theorems in `questions.resource_proof`
/// when resources are present, or returns an `io::Error` with a human-readable diagnostic on refusal.
pub(super) fn check(
    questions: &Questions,
    client: &Client<'_>,
    exports: &[Export<'_>],
    functions: &[Compiled<'_>],
    code: &Code,
    trial: &mut Elaborated<'_>,
) -> io::Result<()> {
    questions.resource_proof.borrow_mut().clear();
    if questions.resource_info.is_empty() {
        return Ok(());
    }

    // 1. Collect all compiled routines (exported/main + called) with their `NativeCode` terms.
    let mut loaded: Vec<LoadedRoutine> = Vec::new();
    let mut seen_nums: HashSet<u64> = HashSet::default();
    let mut parse_arena = trial.module().arena().copy();

    for c in &code.called {
        let Some(num) = c.number else { continue };
        if !seen_nums.insert(num) {
            continue;
        }
        if code.is_extern_number(Some(num)) {
            continue;
        }
        let Ok(body) = trial.imported_value(c.id, &mut Fuel::new(STEPS)) else {
            continue;
        };
        let Some((passing, code_expr)) = parse_passing(trial, &mut parse_arena, &body) else {
            continue;
        };
        let direct_callees: Vec<u64> = c.calls.iter().filter_map(|&idx| code.called[idx].number).collect();
        loaded.push(LoadedRoutine {
            display_name: routines::shown(&c.of),
            fn_path: base_fn_path(&c.of).to_owned(),
            part_expr: c.part(),
            routine_num: num,
            is_export: false,
            code_expr,
            passing,
            direct_callees,
        });
    }

    for f in functions {
        let Some(num) = f.number else { continue };
        if !seen_nums.insert(num) {
            // Export was already registered in `code.called`; mark it as an export root.
            if let Some(existing) = loaded.iter_mut().find(|r| r.routine_num == num) {
                existing.is_export = true;
            }
            continue;
        }
        let Some(idx) = trial.find(&format!("Proof::{}::native", f.name)) else {
            continue;
        };
        let Some(raw) = trial.body(idx).cloned() else {
            continue;
        };
        let body = if let Node::Const(id, _) = &*raw {
            trial.imported_value(*id, &mut Fuel::new(STEPS)).unwrap_or(raw)
        } else {
            raw
        };
        let Some((passing, code_expr)) = parse_passing(trial, &mut parse_arena, &body) else {
            continue;
        };
        let direct_callees: Vec<u64> = f.calls.iter().filter_map(|&idx| code.called[idx].number).collect();
        loaded.push(LoadedRoutine {
            display_name: f.name.to_owned(),
            fn_path: base_fn_path(&f.path).to_owned(),
            part_expr: f.part(),
            routine_num: num,
            is_export: true,
            code_expr,
            passing,
            direct_callees,
        });
    }

    if loaded.is_empty() {
        return Ok(());
    }

    // 2. Discover owner types and linear types from all loaded routines' `Passing` + `AstFnMeta`.
    let linear_types = &questions.resource_info.linear_types;
    let mut tags = TagTable::new();
    for r in &loaded {
        let meta = questions.resource_info.fns.get(&r.fn_path);
        // Register all linear types appearing in params or returns.
        for p in &r.passing.params {
            if !p.erased
                && let Some(shape) = linear_shape_of(trial, linear_types, &p.ty)
            {
                match shape {
                    LinearShape::Direct(k) => { tags.register_linear(k); }
                    LinearShape::Option(k) => { tags.register_option(k); }
                    LinearShape::Result(k) => { tags.register_result(k); }
                }
            }
        }
        let has_mut = meta.is_some_and(|m| m.params.iter().any(|p| p.is_mut));
        let ret_unit = meta.is_some_and(|m| m.ret_is_unit);
        if let Some(ans_ty) = extract_answer_type(trial, &r.passing.ret_ty, has_mut, ret_unit)
            && let Some(shape) = linear_shape_of(trial, linear_types, &ans_ty)
        {
            match shape {
                LinearShape::Direct(k) => { tags.register_linear(k); }
                LinearShape::Option(k) => { tags.register_option(k); }
                LinearShape::Result(k) => { tags.register_result(k); }
            }
        }
        // Register owner types referenced by Option B `steady`, `merge(p)`, `split(p)`, `pin(t)`.
        if let Some(m) = meta
            && let Some(rsig) = &m.resource_sig
        {
            let non_gen: Vec<(usize, &AstParamMeta)> = m
                .params
                .iter()
                .enumerate()
                .filter(|(_, p)| !p.is_generic)
                .collect();
            let mut owner_names: HashSet<&str> = HashSet::default();
            for (orig_i, p) in &non_gen {
                match rsig.params.get(*orig_i).and_then(|x| x.as_ref()) {
                    Some(ResourceParamMode::Steady) => {
                        owner_names.insert(p.name.as_str());
                    }
                    Some(ResourceParamMode::Merge(parent)) => {
                        owner_names.insert(parent.as_str());
                    }
                    _ => {}
                }
            }
            match &rsig.ret {
                Some(ResourceReturnMode::Split(p)) | Some(ResourceReturnMode::Pin(p)) => {
                    owner_names.insert(p.as_str());
                }
                _ => {}
            }
            for (pi, (_, p)) in non_gen.iter().enumerate() {
                if owner_names.contains(p.name.as_str())
                    && let Some(pp) = r.passing.params.get(pi)
                    && !pp.erased
                    && let Some(key) = type_key_of(trial, &pp.ty)
                {
                    tags.register_owner(key);
                }
            }
        }
    }

    // If no loaded routine actually touches any linear or owner type, nothing to check!
    if tags.linear_tags.is_empty() && tags.owner_tags.is_empty() {
        return Ok(());
    }

    // 3. Build `RoutineSigInfo` for every loaded routine.
    let mut sigs: HashMap<u64, RoutineSigInfo> = HashMap::default();
    let mut routine_linear_types: HashMap<u64, BTreeSet<String>> = HashMap::default();
    for r in &loaded {
        let meta = questions.resource_info.fns.get(&r.fn_path);
        let (sig, touched_linears) = build_routine_sig(trial, &mut parse_arena, linear_types, r, meta, &mut tags);
        routine_linear_types.insert(r.routine_num, touched_linears);
        sigs.insert(r.routine_num, sig);
    }

    // 4. Determine which routines are trusted resource primitives vs checked callers.
    // A non-export routine `r` is a trusted leaf primitive iff:
    //   - it is a registered compiler/syscall primitive (`Native::part(native::...)`), OR
    //   - it is defined in the SAME module as at least one `linear` type in its signature and
    //     does NOT call any other routine with a linear type.
    let linear_routine_nums: HashSet<u64> = loaded
        .iter()
        .filter(|r| !routine_linear_types[&r.routine_num].is_empty())
        .map(|r| r.routine_num)
        .collect();

    let mut is_primitive: HashSet<u64> = HashSet::default();
    for r in &loaded {
        if r.is_export {
            continue;
        }
        if r.part_expr.contains("(native::") {
            is_primitive.insert(r.routine_num);
            continue;
        }
        let Some(meta) = questions.resource_info.fns.get(&r.fn_path) else {
            continue;
        };
        let touched = &routine_linear_types[&r.routine_num];
        if touched.is_empty() {
            continue;
        }
        let same_module = touched.iter().any(|lpath| {
            questions
                .resource_info
                .linear_modules
                .get(lpath)
                .is_some_and(|m| m == &meta.module)
        });
        let calls_other_linear = r
            .direct_callees
            .iter()
            .any(|callee| *callee != r.routine_num && linear_routine_nums.contains(callee));
        if same_module && !calls_other_linear {
            is_primitive.insert(r.routine_num);
        }
    }

    // 5. Select which non-primitive routines need checking:
    //    walk the call graph starting at export roots, stopping at trusted resource primitives
    //    (so private syscall helpers behind `open_fd` or `native::files::*` are not checked
    //    as linear callers), and check every reachable non-primitive routine whose own signature
    //    is non-trivial or that calls a non-trivial resource routine.
    let by_num: HashMap<u64, usize> = loaded
        .iter()
        .enumerate()
        .map(|(i, r)| (r.routine_num, i))
        .collect();
    let mut reachable: HashSet<u64> = HashSet::default();
    let mut work: Vec<u64> = loaded
        .iter()
        .filter(|r| r.is_export)
        .map(|r| r.routine_num)
        .collect();
    while let Some(num) = work.pop() {
        if !reachable.insert(num) {
            continue;
        }
        if is_primitive.contains(&num) {
            continue;
        }
        if let Some(&idx) = by_num.get(&num) {
            for &callee in &loaded[idx].direct_callees {
                if !is_primitive.contains(&callee) && !reachable.contains(&callee) {
                    work.push(callee);
                }
            }
        }
    }

    let mut to_check: Vec<&LoadedRoutine> = Vec::new();
    for r in &loaded {
        if !reachable.contains(&r.routine_num) || is_primitive.contains(&r.routine_num) {
            continue;
        }
        let self_res = sigs[&r.routine_num].non_trivial;
        let calls_res = r
            .direct_callees
            .iter()
            .any(|callee| sigs.get(callee).is_some_and(|s| s.non_trivial));
        if self_res || calls_res {
            to_check.push(r);
        }
    }

    if to_check.is_empty() {
        return Ok(());
    }

    // 6. Walk each checked routine's `Native::Code` to build its exact `ResourceSpec`.
    let mut specs: Vec<BuiltSpec> = Vec::with_capacity(to_check.len());
    for r in &to_check {
        let sig = sigs[&r.routine_num].clone();
        let built = build_resource_spec(trial, r, sig, &sigs, &mut tags, &r.code_expr)?;
        specs.push(built);
    }

    // 7. Build the Heather `resource_parts`, `resource_env`, and `resource_spec_k` definitions
    //    and ask the kernel to evaluate `Native::Resource::Bridge::check_many_outcome`.
    let mut all_parts: Vec<String> = Vec::new();
    let mut seen_parts: HashSet<String> = HashSet::default();
    for c in &code.called {
        if code.is_extern_number(c.number) {
            continue;
        }
        let p = c.part();
        if seen_parts.insert(p.clone()) {
            all_parts.push(p);
        }
    }
    for f in functions {
        let p = f.part();
        if seen_parts.insert(p.clone()) {
            all_parts.push(p);
        }
    }
    let mut overrides: Vec<(u64, &RoutineSigInfo)> = sigs
        .values()
        .filter(|s| s.non_trivial)
        .map(|s| (s.routine_num, s))
        .collect();
    overrides.sort_by_key(|(num, _)| *num);

    let mut defs = String::new();
    defs += "    // Linear resource and Option B ownership proofs (`Native::Resource::Bridge`).\n";
    defs += &format!("    fn resource_parts → List<Native::Part> {{ [{}] }}\n\n", all_parts.join(", "));
    let override_items: Vec<String> = overrides
        .iter()
        .map(|(num, s)| format!("({num}, {})", write_signature(s)))
        .collect();
    defs += &format!(
        "    fn resource_env → ℕ → Native::Resource::Signature {{ Native::Resource::Bridge::env_from_parts([{}], resource_parts) }}\n\n",
        override_items.join(", "),
    );

    let mut check_items = Vec::with_capacity(specs.len());
    let mut theorems = String::new();
    for (k, spec) in specs.iter().enumerate() {
        defs += &format!(
            "    // Resource specification for `{}`.\n    fn resource_spec_{k} → Native::Resource::Bridge::ResourceSpec {{ {} }}\n\n",
            spec.display_name,
            write_resource_spec(spec),
        );
        check_items.push(format!("(resource_spec_{k}, {})", spec.part_expr));
        theorems += &format!(
            "    theorem resource_{k}: Native::Resource::Bridge::check_part(resource_env, resource_spec_{k}, {}) = Native::Resource::RoutineResult::passed {{ Refl() }}\n\n",
            spec.part_expr,
        );
    }

    let query = format!(
        "{defs}    fn resource_check_outcome → Nat {{ Native::Resource::Bridge::check_many_outcome(resource_env, [{}]) }}\n",
        check_items.join(", "),
    );
    let mut check_trial = ask(client, "check linear resources", &questions.question(&query))?;
    let idx = check_trial
        .find("Proof::resource_check_outcome")
        .ok_or_else(|| io::Error::other("the resource checker gave no answer"))?;
    let bytes = text(&mut check_trial, idx).map_err(io::Error::other)?;

    match bytes.as_slice() {
        [1] => {
            *questions.resource_proof.borrow_mut() = format!("{defs}{theorems}");
            Ok(())
        }
        [0, rest @ ..] => {
            let msg = decode_refusal(rest, &specs);
            let export = exports.first().expect("at least one export");
            Err(refusal(export, &msg))
        }
        _ => Err(io::Error::other("the resource checker gave an unexpected answer")),
    }
}

/// Build the `RoutineSigInfo` for one loaded routine from its `PassingInfo` and optional `AstFnMeta`.
fn build_routine_sig(
    trial: &mut Elaborated<'_>,
    arena: &mut k1_arena::Arena,
    linear_types: &BTreeSet<String>,
    r: &LoadedRoutine,
    meta: Option<&AstFnMeta>,
    tags: &mut TagTable,
) -> (RoutineSigInfo, BTreeSet<String>) {
    let mut param_modes = vec![RParamMode::Plain; r.passing.total_param_regs];
    let mut touched_linears = BTreeSet::new();

    // Map non-generic AST parameters to `PassingParam`s (1-to-1).
    let non_gen: Vec<(usize, &AstParamMeta)> = meta
        .map(|m| {
            m.params
                .iter()
                .enumerate()
                .filter(|(_, p)| !p.is_generic)
                .collect()
        })
        .unwrap_or_default();
    let aligned = meta.is_some() && non_gen.len() == r.passing.params.len();

    // Helper: find the SSA anchor register index for a named parameter.
    let param_reg_by_name = |name: &str| -> Option<usize> {
        if !aligned {
            return None;
        }
        let pos = non_gen.iter().position(|(_, p)| p.name == name)?;
        let pp = r.passing.params.get(pos)?;
        (!pp.erased && pp.reg_count > 0).then_some(pp.reg_start)
    };

    // Track `&mut` parameter indices for aligning return slots, plus any by-value `LinuxDisk` anchor.
    let mut mut_params: Vec<(usize, &PassingParam, Option<usize>, Option<usize>)> = Vec::new();
    let mut linux_disk_anchor: Option<usize> = None;
    // tuple: (passing_idx, pp, owner_tag_opt, linear_tag_opt)

    for (pi, pp) in r.passing.params.iter().enumerate() {
        if pp.erased || pp.reg_count == 0 {
            continue;
        }
        let anchor = pp.reg_start;
        let ast_p = aligned.then(|| non_gen[pi].1);
        let rsig_mode = if aligned {
            meta.and_then(|m| m.resource_sig.as_ref())
                .and_then(|rs| rs.params.get(non_gen[pi].0))
                .and_then(|x| x.as_ref())
        } else {
            None
        };
        let is_mut = ast_p.is_some_and(|p| p.is_mut);

        // Check linear parameter first.
        if let Some(shape) = linear_shape_of(trial, linear_types, &pp.ty) {
            if let TypeKey::Nominal(s) = shape.inner_key() {
                touched_linears.insert(s.clone());
            }
            let tag = match &shape {
                LinearShape::Direct(k) => tags.register_linear(k.clone()),
                LinearShape::Option(k) => tags.register_option(k.clone()),
                LinearShape::Result(k) => tags.register_result(k.clone()),
            };
            if is_mut {
                // `&mut Linear` forwards the exact linear obligation in and back out!
                param_modes[anchor] = RParamMode::Forward { tag };
                mut_params.push((pi, pp, None, Some(tag)));
            } else {
                param_modes[anchor] = match rsig_mode {
                    Some(ResourceParamMode::Merge(parent)) => {
                        if let Some(parent_reg) = param_reg_by_name(parent) {
                            RParamMode::MergeInto { parent_reg, tag }
                        } else {
                            RParamMode::Consume { tag }
                        }
                    }
                    Some(ResourceParamMode::Unpin) => RParamMode::Unpin { tag },
                    Some(ResourceParamMode::Forward) => RParamMode::Forward { tag },
                    _ => RParamMode::Consume { tag },
                };
            }
            continue;
        }

        // Check owner parameter (`&mut Owner`, `&mut steady Owner`, or `LinuxDisk` in `start` / `native::files`).
        if let Some(key) = type_key_of(trial, &pp.ty) {
            let is_linux_disk = matches!(&key, TypeKey::Nominal(s) if s == "std::world::disk::LinuxDisk");
            if let Some(otag) = tags.owner_tag(&key) {
                let is_owner_ref = is_mut
                    || is_linux_disk
                    || matches!(rsig_mode, Some(ResourceParamMode::Steady));
                if is_owner_ref {
                    let steady = matches!(rsig_mode, Some(ResourceParamMode::Steady));
                    param_modes[anchor] = RParamMode::Borrow { tag: otag, reads: false, steady };
                    if is_linux_disk && linux_disk_anchor.is_none() {
                        linux_disk_anchor = Some(anchor);
                    }
                }
                if is_mut {
                    mut_params.push((pi, pp, Some(otag), None));
                }
                continue;
            }
        }
        if is_mut {
            mut_params.push((pi, pp, None, None));
        }
    }

    // Build return ways!
    let mut ways: Vec<Vec<RReturnMode>> = r
        .passing
        .way_lens
        .iter()
        .map(|&len| vec![RReturnMode::Plain; len])
        .collect();
    let mut way_meta: Vec<Vec<ReturnSlotMeta>> = r
        .passing
        .way_lens
        .iter()
        .map(|&len| vec![ReturnSlotMeta::Plain; len])
        .collect();

    let has_mut = !mut_params.is_empty();
    let ret_is_unit = meta.is_some_and(|m| m.ret_is_unit);
    let rsig_ret = meta.and_then(|m| m.resource_sig.as_ref()).and_then(|rs| rs.ret.as_ref());
    let lent_total: usize = mut_params.iter().map(|(_, pp, ..)| pp.reg_count).sum();

    // 1. Place `&mut` return slots at the suffix of Way 0 (exact match with `Lends::returned`).
    if has_mut && !ways.is_empty() {
        let way0_len = ways[0].len();
        if lent_total <= way0_len {
            let mut cursor = way0_len - lent_total;
            for &(_, pp, otag_opt, ltag_opt) in &mut_params {
                if pp.reg_count > 0 {
                    if let Some(ltag) = ltag_opt {
                        let mode = RReturnMode::Forwarded { param_reg: pp.reg_start };
                        ways[0][cursor] = mode;
                        way_meta[0][cursor] = ReturnSlotMeta::Linear {
                            tag: ltag,
                            parent_arg: None,
                            pin_arg: None,
                            forwarded_arg: Some(pp.reg_start),
                        };
                    } else if otag_opt.is_some() {
                        way_meta[0][cursor] = ReturnSlotMeta::OwnerBack { arg_reg: pp.reg_start };
                    }
                }
                cursor += pp.reg_count;
            }
        }
    } else if let Some(disk_reg) = linux_disk_anchor {
        // For by-value `LinuxDisk` syscalls (`open`, `read_into`, `close`), propagate `OwnerBack`
        // on every return slot typed `Native::Ty::thing(Native::Lent::disk)`.
        for (w, wtys) in r.passing.way_tys.iter().enumerate() {
            for (slot, ty_expr) in wtys.iter().enumerate() {
                if is_disk_thing_ty(trial, arena, ty_expr) {
                    way_meta[w][slot] = ReturnSlotMeta::OwnerBack { arg_reg: disk_reg };
                }
            }
        }
    }

    // 2. Place linear Answer slots (either direct `L`, `Kept` `Option<L>`/`Result<L, E>` in Way 0,
    //    or multi-way `Result<L, E>` / `Option<L>` when there are no `&mut` params).
    let no_answer = ret_is_unit || (has_mut && ways.len() == 1 && ways[0].len() == lent_total);
    if let Some(ans_ty) = extract_answer_type(trial, &r.passing.ret_ty, has_mut, no_answer)
        && let Some(shape) = linear_shape_of(trial, linear_types, &ans_ty)
    {
        if let TypeKey::Nominal(s) = shape.inner_key() {
            touched_linears.insert(s.clone());
        }
        let inner_key = shape.inner_key().clone();
        let inner_tag = tags.register_linear(inner_key.clone());

        let (parent_arg, pin_arg, forwarded_arg) = match rsig_ret {
            Some(ResourceReturnMode::Split(p)) => (param_reg_by_name(p), None, None),
            Some(ResourceReturnMode::Pin(t)) => (None, param_reg_by_name(t), None),
            Some(ResourceReturnMode::Forward(p)) => (None, None, param_reg_by_name(p)),
            None => (None, None, None),
        };
        let mk_mode = |tag: usize| -> RReturnMode {
            if let Some(p) = parent_arg {
                RReturnMode::SplitFrom { parent_reg: p, tag }
            } else if let Some(t) = pin_arg {
                RReturnMode::PinOf { target_reg: t, tag }
            } else if let Some(f) = forwarded_arg {
                RReturnMode::Forwarded { param_reg: f }
            } else {
                RReturnMode::Fresh { tag }
            }
        };

        match shape {
            LinearShape::Direct(_) => {
                if !ways.is_empty() && !ways[0].is_empty() {
                    let mode = mk_mode(inner_tag);
                    ways[0][0] = mode;
                    way_meta[0][0] = ReturnSlotMeta::Linear {
                        tag: inner_tag,
                        parent_arg,
                        pin_arg,
                        forwarded_arg,
                    };
                }
            }
            LinearShape::Result(_) => {
                if ways.len() == 2 && !has_mut {
                    // Multi-way `Result<L, E>`: Way 0 is `Ok(L)`, Way 1 is `Err(E)`.
                    if !ways[0].is_empty() {
                        let mode = mk_mode(inner_tag);
                        ways[0][0] = mode;
                        way_meta[0][0] = ReturnSlotMeta::Linear {
                            tag: inner_tag,
                            parent_arg,
                            pin_arg,
                            forwarded_arg,
                        };
                    }
                } else if !ways.is_empty() && ways[0].len() >= 2 {
                    // `Kept` `Result<L, E>` inside 1-way return (`Pair(Result<L, E>, &mut ...)`).
                    // Slot 0 = tag (`false = Ok`, `true = Err`), Slot 1 = `L` anchor.
                    let sum_tag = tags.register_result(inner_key);
                    let mode = mk_mode(sum_tag);
                    ways[0][0] = mode;
                    way_meta[0][0] = ReturnSlotMeta::KeptSum {
                        sum_tag,
                        inner_tag,
                        payload_offset: 1,
                        payload_on_true: false,
                        parent_arg,
                        pin_arg,
                        forwarded_arg,
                    };
                }
            }
            LinearShape::Option(_) => {
                if ways.len() == 2 && !has_mut {
                    // Multi-way `Option<L>`: Way 0 is `None`, Way 1 is `Some(L)`.
                    if !ways[1].is_empty() {
                        let mode = mk_mode(inner_tag);
                        ways[1][0] = mode;
                        way_meta[1][0] = ReturnSlotMeta::Linear {
                            tag: inner_tag,
                            parent_arg,
                            pin_arg,
                            forwarded_arg,
                        };
                    }
                } else if !ways.is_empty() && ways[0].len() >= 2 {
                    // `Kept` `Option<L>`: Slot 0 = tag (`false = None`, `true = Some`), Slot 1 = `L` anchor.
                    let sum_tag = tags.register_option(inner_key);
                    let mode = mk_mode(sum_tag);
                    ways[0][0] = mode;
                    way_meta[0][0] = ReturnSlotMeta::KeptSum {
                        sum_tag,
                        inner_tag,
                        payload_offset: 1,
                        payload_on_true: true,
                        parent_arg,
                        pin_arg,
                        forwarded_arg,
                    };
                }
            }
        }
    }

    let non_trivial = param_modes.iter().any(|m| !matches!(m, RParamMode::Plain))
        || ways.iter().any(|w| w.iter().any(|m| !matches!(m, RReturnMode::Plain)));

    (
        RoutineSigInfo {
            routine_num: r.routine_num,
            param_modes,
            ways,
            way_meta,
            non_trivial,
        },
        touched_linears,
    )
}

// ## `Native::Code` walker computing `ResourceSpec` (`reg_bound`, `arg_origin`, `linear_join`, `op_at`, `branch_at`, `jump_at`)

#[derive(Clone, Debug)]
enum BranchUnpack {
    /// Unpack into zero or more direct linear registers (`Op::unpack(cond, payloads)`).
    Payloads(Vec<(usize, ObVal)>),
    /// Unpack into a nested `KeptSumVal` at `next_tag_reg` (`Op::unpack(cond, [(next_tag_reg, next.sum_ob)])`).
    Nested(Box<(usize, KeptSumVal)>),
}

#[derive(Clone, Debug)]
struct KeptSumVal {
    sum_ob: ObVal,
    on_true: BranchUnpack,
    on_false: BranchUnpack,
}

#[derive(Clone, Debug)]
enum RegState {
    Plain,
    Owner(OriginKind),
    Linear(ObVal),
    KeptSum(KeptSumVal),
}

impl RegState {
    fn is_linear(&self) -> bool {
        matches!(self, Self::Linear(_) | Self::KeptSum(_))
    }

    fn obligation(&self) -> Option<&ObVal> {
        match self {
            Self::Linear(ob) => Some(ob),
            Self::KeptSum(ks) => Some(&ks.sum_ob),
            Self::Plain | Self::Owner(_) => None,
        }
    }
}

#[derive(Clone)]
struct BlockJump {
    jump_id: usize,
    srcs: Vec<usize>,
    slot_states: Vec<RegState>,
    slot_bools: Vec<Option<bool>>,
    post_outer: Vec<RegState>,
}

#[derive(Clone)]
enum LabelEntry {
    Exit(usize),
    Block {
        base: usize,
        arity: usize,
        joined: Vec<Option<RegState>>,
        jumps: Vec<BlockJump>,
        has_call_entry: bool,
        exit_state: Option<Vec<RegState>>,
    },
    Loop {
        base: usize,
        #[allow(dead_code)]
        arity: usize,
    },
}

/// Evaluate an expression to WHNF in a cloned `k1_arena::Arena` under local binder context `ctx`.
fn eval_whnf_in(arena: &mut k1_arena::Arena, ctx: &[Expr], e: &Expr) -> Option<Expr> {
    arena.evaluate(0, ctx, e, &mut Fuel::new(1_000_000)).ok()
}

/// Evaluate a closed expression to WHNF in a cloned `k1_arena::Arena`.
fn eval_whnf(arena: &mut k1_arena::Arena, e: &Expr) -> Option<Expr> {
    eval_whnf_in(arena, &[], e)
}

/// Evaluate a Heather `List` expression element-by-element using `arena` WHNF reduction.
fn eval_list_exprs_in(
    trial: &Elaborated<'_>,
    arena: &mut k1_arena::Arena,
    ctx: &[Expr],
    mut e: Expr,
) -> Option<Vec<Expr>> {
    let mut out = Vec::new();
    loop {
        let whnf = eval_whnf_in(arena, ctx, &e)?;
        let (_, _, name, args) = expr_head(trial, &whnf)?;
        if name == "Nil" || name == "List::Nil" {
            return Some(out);
        }
        let [_, head, tail] = &args[..] else { return None };
        out.push(head.clone());
        e = tail.clone();
    }
}

fn eval_list_exprs(trial: &Elaborated<'_>, arena: &mut k1_arena::Arena, e: Expr) -> Option<Vec<Expr>> {
    eval_list_exprs_in(trial, arena, &[], e)
}

/// Check whether a `Native::Ty` expression reduces to `Native::Ty::thing(Native::Lent::disk)`.
fn is_disk_thing_ty(trial: &Elaborated<'_>, arena: &mut k1_arena::Arena, e: &Expr) -> bool {
    let Some(whnf) = eval_whnf(arena, e) else { return false };
    let Some((_, _, name, args)) = expr_head(trial, &whnf) else { return false };
    if name.rsplit("::").next() != Some("thing") {
        return false;
    }
    let Some(arg0) = args.first() else { return false };
    let Some(arg0_whnf) = eval_whnf(arena, arg0) else { return false };
    let Some((_, _, lent_name, _)) = expr_head(trial, &arg0_whnf) else { return false };
    lent_name.rsplit("::").next() == Some("disk")
}

/// Resolve any `Native::Routine` expression in `Native::Code::call` (direct `Routine::mk`,
/// `NativeCode::routine(c)` / `NativeCodeOn::routine(c)` projections, `forward_given`, etc.)
/// to `(routine_number, way_arities)`.
fn resolve_routine(
    trial: &Elaborated<'_>,
    arena: &mut k1_arena::Arena,
    f: &Expr,
) -> Option<(u64, Vec<usize>)> {
    let whnf = eval_whnf(arena, f)?;
    let (_, args) = whnf.spine();
    let num_expr = eval_whnf(arena, args.first()?)?;
    let num = match &*num_expr {
        Node::NatLit(n) => *n,
        _ => nat_lit(&num_expr)? as u64,
    };
    let ways = eval_list_exprs(trial, arena, args.get(2)?.clone())?;
    let mut way_lens = Vec::with_capacity(ways.len());
    for w in ways {
        let tys = eval_list_exprs(trial, arena, w)?;
        way_lens.push(tys.len());
    }
    Some((num, way_lens))
}

fn push_unique_origin(dst: &mut Vec<OriginKind>, o: OriginKind) {
    if !dst.contains(&o) {
        dst.push(o);
    }
}

fn relocate_payloads(
    payloads: &[(usize, ObVal)],
    srcs: &[usize],
    tag_slot: usize,
    base: usize,
) -> Vec<(usize, ObVal)> {
    payloads
        .iter()
        .map(|(preg, pob)| {
            let dst = srcs
                .iter()
                .position(|&s| s == *preg)
                .map_or(base + tag_slot + 1, |j| base + j);
            (dst, pob.clone())
        })
        .collect()
}

fn relocate_branch_unpack(
    arm: &BranchUnpack,
    srcs: &[usize],
    tag_slot: usize,
    base: usize,
) -> BranchUnpack {
    match arm {
        BranchUnpack::Payloads(pays) => {
            BranchUnpack::Payloads(relocate_payloads(pays, srcs, tag_slot, base))
        }
        BranchUnpack::Nested(boxed) => {
            let (next_reg, next_ks) = boxed.as_ref();
            let pos = srcs.iter().position(|&s| s == *next_reg);
            let new_next = pos.map_or(base + tag_slot + 1, |j| base + j);
            let next_slot = pos.unwrap_or(tag_slot + 1);
            BranchUnpack::Nested(Box::new((
                new_next,
                relocate_kept_sum(next_ks, srcs, next_slot, base),
            )))
        }
    }
}

fn relocate_kept_sum(ks: &KeptSumVal, srcs: &[usize], tag_slot: usize, base: usize) -> KeptSumVal {
    KeptSumVal {
        sum_ob: ks.sum_ob.clone(),
        on_true: relocate_branch_unpack(&ks.on_true, srcs, tag_slot, base),
        on_false: relocate_branch_unpack(&ks.on_false, srcs, tag_slot, base),
    }
}

fn unpack_branch_arm(cond_reg: usize, arm: BranchUnpack, arm_state: &mut Vec<RegState>) -> OpVal {
    arm_state[cond_reg] = RegState::Plain;
    match arm {
        BranchUnpack::Payloads(pays) => {
            let op = OpVal::Unpack { src: cond_reg, dsts: pays.clone() };
            for (preg, pob) in pays {
                ensure_len(arm_state, preg + 1);
                arm_state[preg] = RegState::Linear(pob);
            }
            op
        }
        BranchUnpack::Nested(boxed) => {
            let (next_reg, next_ks) = *boxed;
            let op = OpVal::Unpack {
                src: cond_reg,
                dsts: vec![(next_reg, next_ks.sum_ob.clone())],
            };
            ensure_len(arm_state, next_reg + 1);
            arm_state[next_reg] = RegState::KeptSum(next_ks);
            op
        }
    }
}

struct Walker<'a, 'b> {
    trial: &'a Elaborated<'b>,
    arena: k1_arena::Arena,
    sig: &'a RoutineSigInfo,
    sigs: &'a HashMap<u64, RoutineSigInfo>,
    tags: &'a mut TagTable,
    next_id: usize,
    max_reg: usize,
    arg_origins: BTreeMap<(usize, usize), OriginKind>,
    linear_joins: BTreeMap<usize, Vec<bool>>,
    ops_at: BTreeMap<usize, OpVal>,
    branches_at: BTreeMap<usize, (OpVal, OpVal)>,
    jumps_at: BTreeMap<usize, OpVal>,
}

impl<'a, 'b> Walker<'a, 'b> {
    fn alloc_id(&mut self) -> usize {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn resolve_origin(state: &[RegState], reg: usize) -> OriginKind {
        match state.get(reg) {
            Some(RegState::Owner(o)) => *o,
            _ => OriginKind::Reg(reg),
        }
    }

    /// Recursively build a decision-tree `BranchUnpack` separating jumps in `subset` that carry
    /// different varying linear payloads (e.g. 1-level `Leaving<State, EarlyReturn>` or 2-level
    /// `Leaving<ContinueState, Leaving<BreakState, EarlyReturn>>` from a loop with `break` + `?`).
    #[allow(clippy::too_many_arguments)]
    fn build_unpack_tree(
        &mut self,
        base: usize,
        arity: usize,
        all_lin: &[bool],
        used_tags: &[bool],
        subset: &[(&BlockJump, Vec<(usize, ObVal)>)],
        union_deps: &[OriginKind],
        union_pins: &[OriginKind],
    ) -> Option<BranchUnpack> {
        let first_slots: Vec<usize> = subset.first()?.1.iter().map(|(si, _)| *si).collect();
        let all_same = subset.iter().all(|(_, pays)| {
            pays.len() == first_slots.len()
                && pays.iter().zip(&first_slots).all(|((si, _), fs)| si == fs)
        });
        if all_same {
            let pays = subset[0]
                .1
                .iter()
                .map(|(si, ob)| (base + *si, ob.clone()))
                .collect();
            return Some(BranchUnpack::Payloads(pays));
        }

        // Find the first unused Bool slot that cleanly splits `subset` into non-empty `true` and `false` groups.
        for t in 0..arity {
            if all_lin[t] || used_tags[t] {
                continue;
            }
            if !subset.iter().all(|(j, _)| {
                matches!(j.slot_states.get(t), Some(RegState::Plain))
                    && j.slot_bools.get(t).copied().flatten().is_some()
            }) {
                continue;
            }
            let true_sub: Vec<_> = subset
                .iter()
                .filter(|(j, _)| j.slot_bools[t] == Some(true))
                .cloned()
                .collect();
            let false_sub: Vec<_> = subset
                .iter()
                .filter(|(j, _)| j.slot_bools[t] == Some(false))
                .cloned()
                .collect();
            if true_sub.is_empty() || false_sub.is_empty() {
                continue;
            }
            let mut next_used = used_tags.to_vec();
            next_used[t] = true;
            let Some(on_true) =
                self.build_unpack_tree(base, arity, all_lin, &next_used, &true_sub, union_deps, union_pins)
            else {
                continue;
            };
            let Some(on_false) =
                self.build_unpack_tree(base, arity, all_lin, &next_used, &false_sub, union_deps, union_pins)
            else {
                continue;
            };
            let shape: Vec<(usize, usize)> = subset
                .iter()
                .find(|(_, p)| !p.is_empty())
                .map(|(_, p)| p.iter().map(|(si, ob)| (*si, ob.tag)).collect())
                .unwrap_or_default();
            let tag = self.tags.register_multi_sum(shape, false);
            let sum_ob = ObVal {
                tag,
                deps: union_deps.to_vec(),
                pins: union_pins.to_vec(),
            };
            return Some(BranchUnpack::Nested(Box::new((
                base + t,
                KeptSumVal { sum_ob, on_true, on_false },
            ))));
        }
        None
    }

    /// Detect heterogeneous `Block` joins (such as `Leaving` / nested `Leaving` from loops with
    /// `break` and early `?` returns) and synthesize pre-jump `Op::pack` into the outer
    /// discriminating `Bool` tag slot.
    fn try_pack_heterogeneous_block(
        &mut self,
        block_id: usize,
        base: usize,
        arity: usize,
        joined: &[Option<RegState>],
        jumps: &[BlockJump],
        state: &mut Vec<RegState>,
    ) -> bool {
        if jumps.len() < 2 || arity == 0 {
            return false;
        }
        let mut any_lin = vec![false; arity];
        let mut all_lin = vec![true; arity];
        for j in jumps {
            for i in 0..arity {
                let is_l = j.slot_states.get(i).is_some_and(RegState::is_linear);
                any_lin[i] |= is_l;
                all_lin[i] &= is_l;
            }
        }
        if any_lin == all_lin {
            return false;
        }

        // Collect each jump's varying linear payloads and the union of all deps/pins.
        let mut union_deps: Vec<OriginKind> = Vec::new();
        let mut union_pins: Vec<OriginKind> = Vec::new();
        let mut annotated: Vec<(&BlockJump, Vec<(usize, ObVal)>)> = Vec::with_capacity(jumps.len());
        for j in jumps {
            let lins: Vec<(usize, ObVal)> = (0..arity)
                .filter(|&i| !all_lin[i])
                .filter_map(|i| j.slot_states.get(i)?.obligation().map(|ob| (i, ob.clone())))
                .collect();
            for (_, ob) in &lins {
                for &d in &ob.deps {
                    push_unique_origin(&mut union_deps, d);
                }
                for &p in &ob.pins {
                    push_unique_origin(&mut union_pins, p);
                }
            }
            annotated.push((j, lins));
        }

        let used_tags = vec![false; arity];
        let Some(BranchUnpack::Nested(boxed)) =
            self.build_unpack_tree(base, arity, &all_lin, &used_tags, &annotated, &union_deps, &union_pins)
        else {
            return false;
        };
        let (root_reg, root_ks) = *boxed;
        let tag_slot = root_reg - base;
        let sum_tag = root_ks.sum_ob.tag;

        // Emit pre-jump `Op::pack` on every incoming jump into `j.srcs[tag_slot]`.
        for (j, pays) in &annotated {
            let dst = j.srcs[tag_slot];
            let pack_srcs: Vec<usize> = pays.iter().map(|(si, _)| j.srcs[*si]).collect();
            let mut have_deps = Vec::new();
            let mut have_pins = Vec::new();
            for (_, ob) in pays {
                for &d in &ob.deps {
                    push_unique_origin(&mut have_deps, d);
                }
                for &p in &ob.pins {
                    push_unique_origin(&mut have_pins, p);
                }
            }
            let extra_deps: Vec<OriginKind> =
                union_deps.iter().copied().filter(|d| !have_deps.contains(d)).collect();
            let extra_pins: Vec<OriginKind> =
                union_pins.iter().copied().filter(|p| !have_pins.contains(p)).collect();
            self.jumps_at.entry(j.jump_id).or_insert(OpVal::Pack {
                dst,
                srcs: pack_srcs,
                tag: sum_tag,
                extra_deps,
                extra_pins,
            });
        }

        // Merge outer register state (`0..base`): any outer linear handle moved/packed/closed on
        // any incoming jump is now `Plain`.
        let mut merged_outer = jumps[0].post_outer.clone();
        merged_outer.truncate(base);
        for j in &jumps[1..] {
            for r in 0..base.min(merged_outer.len()).min(j.post_outer.len()) {
                if matches!(j.post_outer[r], RegState::Plain) && merged_outer[r].is_linear() {
                    merged_outer[r] = RegState::Plain;
                }
            }
        }
        *state = merged_outer;
        ensure_len(state, base + arity);

        let mut flags = vec![false; arity];
        for i in 0..arity {
            if i == tag_slot {
                flags[i] = true;
                state[base + i] = RegState::KeptSum(root_ks.clone());
            } else if all_lin[i] {
                flags[i] = true;
                state[base + i] = joined[i].clone().unwrap_or(RegState::Plain);
            } else {
                state[base + i] = match joined[i].as_ref() {
                    Some(RegState::Owner(o)) => RegState::Owner(*o),
                    _ => RegState::Plain,
                };
            }
        }
        self.linear_joins.entry(block_id).or_insert(flags);
        true
    }

    fn walk(
        &mut self,
        code: &Expr,
        scope_size: usize,
        state: &mut Vec<RegState>,
        direct_bits: &mut HashMap<usize, bool>,
        const_bools: &mut HashMap<usize, bool>,
        labels: &mut Vec<LabelEntry>,
    ) -> io::Result<()> {
        self.max_reg = self.max_reg.max(scope_size);
        let (_, _, name, args) = expr_head(self.trial, code)
            .ok_or_else(|| io::Error::other("resource checker: unexpected Native::Code node"))?;
        match name.rsplit("::").next().unwrap_or("") {
            "jump" => {
                // jump(outs, ts, us, l, xs)
                let id = self.alloc_id();
                let lbl_idx = parse_in_index(self.trial, args[3].clone())
                    .ok_or_else(|| io::Error::other("resource checker: invalid jump label"))?;
                let srcs = parse_places(self.trial, args[4].clone())
                    .ok_or_else(|| io::Error::other("resource checker: invalid jump places"))?;
                let label_pos = labels.len().checked_sub(1 + lbl_idx)
                    .ok_or_else(|| io::Error::other("resource checker: label out of range"))?;
                match labels[label_pos].clone() {
                    LabelEntry::Exit(w) => {
                        self.max_reg = self.max_reg.max(scope_size + srcs.len());
                        // If routine exit way `w` returns a `KeptSum` built from a constant tag flag
                        // (`Ok(f)` / `Err(e)` / `Some(f)` / `None`), emit pre-jump `Op::pack`!
                        if let Some(meta_slots) = self.sig.way_meta.get(w) {
                            for (i, slot_meta) in meta_slots.iter().enumerate() {
                                if let ReturnSlotMeta::KeptSum {
                                    sum_tag,
                                    payload_offset,
                                    payload_on_true,
                                    parent_arg,
                                    pin_arg,
                                    ..
                                } = slot_meta
                                    && let Some(&tag_reg) = srcs.get(i)
                                    && !state.get(tag_reg).is_some_and(RegState::is_linear)
                                    && let Some(&flag_val) = const_bools.get(&tag_reg)
                                {
                                    let (deps, pins) = expected_deps_pins(*parent_arg, *pin_arg);
                                    let pack_op = if flag_val == *payload_on_true {
                                        let payload_reg = srcs.get(i + payload_offset).copied().unwrap_or(0);
                                        OpVal::Pack {
                                            dst: tag_reg,
                                            srcs: vec![payload_reg],
                                            tag: *sum_tag,
                                            extra_deps: vec![],
                                            extra_pins: vec![],
                                        }
                                    } else {
                                        OpVal::Pack {
                                            dst: tag_reg,
                                            srcs: vec![],
                                            tag: *sum_tag,
                                            extra_deps: deps,
                                            extra_pins: pins,
                                        }
                                    };
                                    self.jumps_at.entry(id).or_insert(pack_op);
                                }
                            }
                        }
                    }
                    LabelEntry::Block { base, arity, .. } => {
                        let tmp = scope_size.max(base + srcs.len());
                        self.max_reg = self.max_reg.max(tmp + srcs.len());
                        let mut post = state.clone();
                        post.truncate(base);
                        let mut slot_states = Vec::with_capacity(arity);
                        let mut slot_bools = Vec::with_capacity(arity);
                        if let LabelEntry::Block { joined, jumps, exit_state, .. } = &mut labels[label_pos] {
                            for (i, &src) in srcs.iter().enumerate().take(arity) {
                                let st = state.get(src).cloned().unwrap_or(RegState::Plain);
                                slot_states.push(st.clone());
                                slot_bools.push(const_bools.get(&src).copied());
                                if st.is_linear() && src < post.len() {
                                    post[src] = RegState::Plain;
                                }
                                let relocated = match st {
                                    RegState::KeptSum(ks) => {
                                        RegState::KeptSum(relocate_kept_sum(&ks, &srcs, i, base))
                                    }
                                    other => other,
                                };
                                merge_joined_slot(&mut joined[i], relocated);
                            }
                            jumps.push(BlockJump {
                                jump_id: id,
                                srcs: srcs.clone(),
                                slot_states,
                                slot_bools,
                                post_outer: post.clone(),
                            });
                            if exit_state.is_none() {
                                *exit_state = Some(post);
                            }
                        }
                    }
                    LabelEntry::Loop { base, .. } => {
                        let tmp = scope_size.max(base + srcs.len());
                        self.max_reg = self.max_reg.max(tmp + srcs.len());
                    }
                }
            }
            "set" => {
                // set(outs, ts, o, xs, rest)
                let _id = self.alloc_id();
                let dst = scope_size;
                self.max_reg = self.max_reg.max(dst + 1);
                let op_expr = &args[2];
                let xs = parse_places(self.trial, args[3].clone()).unwrap_or_default();
                let mut dst_state = RegState::Plain;
                let mut flag_val: Option<bool> = None;
                if let Some((_, _, op_name, op_args)) = expr_head(self.trial, op_expr) {
                    match op_name.rsplit("::").next().unwrap_or("") {
                        "flag" => {
                            if let Some((_, _, bname, _)) = op_args.first().and_then(|e| expr_head(self.trial, e)) {
                                flag_val = Some(bname.ends_with("true"));
                            }
                        }
                        // Buffer operations preserving owner identity across SSA re-binding.
                        "store" | "store_item" | "prefix" | "suffix" | "copy_over" | "put_lanes" => {
                            if let Some(&src0) = xs.first()
                                && let Some(RegState::Owner(o)) = state.get(src0)
                            {
                                dst_state = RegState::Owner(*o);
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(b) = flag_val {
                    direct_bits.insert(dst, b);
                    const_bools.insert(dst, b);
                } else {
                    direct_bits.remove(&dst);
                    const_bools.remove(&dst);
                }
                ensure_len(state, dst + 1);
                state[dst] = dst_state;
                self.walk(&args[4], scope_size + 1, state, direct_bits, const_bools, labels)?;
            }
            "branch" => {
                // branch(outs, ts, c, yes, no)
                let id = self.alloc_id();
                let cond_reg = parse_place_num(&args[2])
                    .ok_or_else(|| io::Error::other("resource checker: invalid branch condition"))?;
                let mut yes_state = state.clone();
                let mut no_state = state.clone();
                let mut yes_direct = direct_bits.clone();
                let mut no_direct = direct_bits.clone();
                let mut yes_bools = const_bools.clone();
                let mut no_bools = const_bools.clone();

                if let Some(RegState::KeptSum(ks)) = state.get(cond_reg).cloned() {
                    let yes_op = unpack_branch_arm(cond_reg, ks.on_true, &mut yes_state);
                    let no_op = unpack_branch_arm(cond_reg, ks.on_false, &mut no_state);
                    self.branches_at.entry(id).or_insert((yes_op, no_op));
                }

                // Mirror `outline_code_at`'s constant-bit dead-branch elimination 1-to-1 so preorder
                // node IDs match exactly and unreachable constant-flag arms never pollute joins.
                match direct_bits.get(&cond_reg).copied() {
                    Some(true) => {
                        self.walk(&args[3], scope_size, &mut yes_state, &mut yes_direct, &mut yes_bools, labels)?;
                    }
                    Some(false) => {
                        self.walk(&args[4], scope_size, &mut no_state, &mut no_direct, &mut no_bools, labels)?;
                    }
                    None => {
                        self.walk(&args[3], scope_size, &mut yes_state, &mut yes_direct, &mut yes_bools, labels)?;
                        self.walk(&args[4], scope_size, &mut no_state, &mut no_direct, &mut no_bools, labels)?;
                    }
                }
            }
            "block" => {
                // block(outs, ts, us, first, then)
                let id = self.alloc_id();
                let base = scope_size;
                let us = parse_list_exprs(self.trial, args[2].clone())
                    .ok_or_else(|| io::Error::other("resource checker: invalid block types"))?;
                let arity = us.len();
                self.max_reg = self.max_reg.max(base + arity);

                labels.push(LabelEntry::Block {
                    base,
                    arity,
                    joined: vec![None; arity],
                    jumps: Vec::new(),
                    has_call_entry: false,
                    exit_state: None,
                });
                let mut first_state = state.clone();
                let mut first_direct = direct_bits.clone();
                let mut first_bools = const_bools.clone();
                self.walk(&args[3], scope_size, &mut first_state, &mut first_direct, &mut first_bools, labels)?;
                let popped = labels.pop().unwrap();
                let LabelEntry::Block { joined, jumps, has_call_entry, exit_state, .. } = popped else {
                    unreachable!()
                };

                // Mask `direct_bits` at `base` (matching `mask_bits(bits, base)` in `outline_code_at`)
                // and propagate unanimous constant `Bool` values across pure-jump `Block` joins into
                // `const_bools` (for downstream `Op::pack` on `Leaving` / `KeptSum` exits).
                direct_bits.retain(|&k, _| k < base);
                const_bools.retain(|&k, _| k < base);
                if !has_call_entry && !jumps.is_empty() {
                    for i in 0..arity {
                        if let Some(Some(b0)) = jumps[0].slot_bools.get(i).copied()
                            && jumps[1..].iter().all(|j| j.slot_bools.get(i).copied() == Some(Some(b0)))
                        {
                            const_bools.insert(base + i, b0);
                        }
                    }
                }

                if !has_call_entry
                    && self.try_pack_heterogeneous_block(id, base, arity, &joined, &jumps, state)
                {
                    self.walk(&args[4], base + arity, state, direct_bits, const_bools, labels)?;
                    return Ok(());
                }

                if let Some(mut post) = exit_state {
                    post.truncate(base);
                    *state = post;
                } else {
                    state.truncate(base);
                }
                let mut flags = vec![false; arity];
                ensure_len(state, base + arity);
                for i in 0..arity {
                    let st = joined[i].clone().unwrap_or(RegState::Plain);
                    if st.is_linear() {
                        flags[i] = true;
                    }
                    state[base + i] = st;
                }
                if flags.iter().any(|&b| b) {
                    self.linear_joins.entry(id).or_insert(flags);
                }
                self.walk(&args[4], base + arity, state, direct_bits, const_bools, labels)?;
            }
            "repeat" => {
                // repeat(outs, ts, us, start, body)
                let id = self.alloc_id();
                let base = scope_size;
                let us = parse_list_exprs(self.trial, args[2].clone())
                    .ok_or_else(|| io::Error::other("resource checker: invalid repeat types"))?;
                let arity = us.len();
                let start_regs = parse_places(self.trial, args[3].clone())
                    .ok_or_else(|| io::Error::other("resource checker: invalid repeat start"))?;
                self.max_reg = self.max_reg.max(base + arity);

                let mut body_state = state.clone();
                ensure_len(&mut body_state, base + arity);
                let mut flags = vec![false; arity];
                for (i, &src) in start_regs.iter().enumerate().take(arity) {
                    let st = state.get(src).cloned().unwrap_or(RegState::Plain);
                    if st.is_linear() {
                        flags[i] = true;
                        body_state[src] = RegState::Plain;
                    }
                    let relocated = match st {
                        RegState::KeptSum(ks) => {
                            RegState::KeptSum(relocate_kept_sum(&ks, &start_regs, i, base))
                        }
                        other => other,
                    };
                    body_state[base + i] = relocated;
                }
                if flags.iter().any(|&b| b) {
                    self.linear_joins.entry(id).or_insert(flags);
                }

                labels.push(LabelEntry::Loop { base, arity });
                let mut body_direct = direct_bits.clone();
                body_direct.retain(|&k, _| k < base);
                let mut body_bools = const_bools.clone();
                body_bools.retain(|&k, _| k < base);
                self.walk(&args[4], base + arity, &mut body_state, &mut body_direct, &mut body_bools, labels)?;
                labels.pop();
            }
            "call" => {
                // call(outs, ts, f, xs, ls)
                let id = self.alloc_id();
                let (callee_num, callee_way_lens) = resolve_routine(self.trial, &mut self.arena, &args[2])
                    .ok_or_else(|| io::Error::other("resource checker: could not resolve callee routine"))?;
                let arg_regs = parse_places(self.trial, args[3].clone())
                    .ok_or_else(|| io::Error::other("resource checker: invalid call args"))?;
                let route_idxs = parse_routes(self.trial, args[4].clone())
                    .ok_or_else(|| io::Error::other("resource checker: invalid call routes"))?;

                let callee_sig = self.sigs.get(&callee_num);

                // Record exact per-call owner origins `(call_id, reg) -> origin` so distinct calls
                // reusing the same register across branches never collide.
                if let Some(csig) = callee_sig {
                    for (ai, mode) in csig.param_modes.iter().enumerate() {
                        if matches!(mode, RParamMode::Borrow { .. })
                            && let Some(&r) = arg_regs.get(ai)
                            && let Some(RegState::Owner(o)) = state.get(r)
                            && *o != OriginKind::Reg(r)
                        {
                            self.arg_origins.entry((id, r)).or_insert(*o);
                        }
                    }
                }

                // Compute forwarded states from current `state` before writing return slots.
                for (w, (&lbl_idx, &way_arity)) in route_idxs.iter().zip(&callee_way_lens).enumerate() {
                    let label_pos = labels.len().checked_sub(1 + lbl_idx)
                        .ok_or_else(|| io::Error::other("resource checker: call route out of range"))?;
                    match labels[label_pos].clone() {
                        LabelEntry::Exit(_) => {
                            self.max_reg = self.max_reg.max(scope_size + way_arity);
                        }
                        LabelEntry::Block { base, arity, .. } => {
                            self.max_reg = self.max_reg.max(base + way_arity);
                            let mut post = state.clone();
                            post.truncate(base);
                            if let Some(csig) = callee_sig {
                                for (ai, mode) in csig.param_modes.iter().enumerate() {
                                    if matches!(
                                        mode,
                                        RParamMode::Consume { .. }
                                            | RParamMode::MergeInto { .. }
                                            | RParamMode::Unpin { .. }
                                            | RParamMode::Forward { .. }
                                    ) && let Some(&r) = arg_regs.get(ai)
                                        && r < post.len()
                                    {
                                        post[r] = RegState::Plain;
                                    }
                                }
                            }
                            if let LabelEntry::Block { joined, has_call_entry, exit_state, .. } = &mut labels[label_pos] {
                                *has_call_entry = true;
                                for (i, slot) in joined.iter_mut().enumerate().take(arity.min(way_arity)) {
                                    let slot_st = callee_sig
                                        .and_then(|cs| cs.way_meta.get(w))
                                        .and_then(|wm| wm.get(i))
                                        .map_or(RegState::Plain, |rm| {
                                            eval_return_slot(rm, &arg_regs, state, base + i)
                                        });
                                    merge_joined_slot(slot, slot_st);
                                }
                                if exit_state.is_none() {
                                    *exit_state = Some(post);
                                }
                            }
                        }
                        LabelEntry::Loop { base, .. } => {
                            self.max_reg = self.max_reg.max(base + way_arity);
                        }
                    }
                }
            }
            other => {
                return Err(io::Error::other(format!("resource checker: unknown Native::Code constructor `{other}`")));
            }
        }
        Ok(())
    }
}

fn eval_return_slot(
    meta: &ReturnSlotMeta,
    arg_regs: &[usize],
    state: &[RegState],
    dst_reg: usize,
) -> RegState {
    match meta {
        ReturnSlotMeta::Plain => RegState::Plain,
        ReturnSlotMeta::OwnerBack { arg_reg } => {
            if let Some(&caller_r) = arg_regs.get(*arg_reg) {
                RegState::Owner(Walker::resolve_origin(state, caller_r))
            } else {
                RegState::Plain
            }
        }
        ReturnSlotMeta::Linear { tag, parent_arg, pin_arg, forwarded_arg, .. } => {
            if let Some(farg) = forwarded_arg
                && let Some(&caller_r) = arg_regs.get(*farg)
                && let Some(st @ (RegState::Linear(_) | RegState::KeptSum(_))) = state.get(caller_r)
            {
                return st.clone();
            }
            let ob = instantiate_ob(*tag, *parent_arg, *pin_arg, arg_regs, state);
            RegState::Linear(ob)
        }
        ReturnSlotMeta::KeptSum {
            sum_tag,
            inner_tag,
            payload_offset,
            payload_on_true,
            parent_arg,
            pin_arg,
            forwarded_arg,
            ..
        } => {
            let sum_ob = if let Some(farg) = forwarded_arg
                && let Some(&caller_r) = arg_regs.get(*farg)
                && let Some(RegState::KeptSum(ks)) = state.get(caller_r)
            {
                ks.sum_ob.clone()
            } else {
                instantiate_ob(*sum_tag, *parent_arg, *pin_arg, arg_regs, state)
            };
            let inner_ob = ObVal {
                tag: *inner_tag,
                deps: sum_ob.deps.clone(),
                pins: sum_ob.pins.clone(),
            };
            let pays = BranchUnpack::Payloads(vec![(dst_reg + payload_offset, inner_ob)]);
            let empty = BranchUnpack::Payloads(vec![]);
            let (on_true, on_false) = if *payload_on_true { (pays, empty) } else { (empty, pays) };
            RegState::KeptSum(KeptSumVal { sum_ob, on_true, on_false })
        }
    }
}

fn instantiate_ob(
    tag: usize,
    parent_arg: Option<usize>,
    pin_arg: Option<usize>,
    arg_regs: &[usize],
    state: &[RegState],
) -> ObVal {
    if let Some(p) = parent_arg {
        let orig = arg_regs.get(p).map_or(OriginKind::Reg(p), |&r| Walker::resolve_origin(state, r));
        ObVal { tag, deps: vec![orig], pins: vec![] }
    } else if let Some(t) = pin_arg {
        let orig = arg_regs.get(t).map_or(OriginKind::Reg(t), |&r| Walker::resolve_origin(state, r));
        ObVal { tag, deps: vec![orig], pins: vec![orig] }
    } else {
        ObVal { tag, deps: vec![], pins: vec![] }
    }
}

fn expected_deps_pins(parent_arg: Option<usize>, pin_arg: Option<usize>) -> (Vec<OriginKind>, Vec<OriginKind>) {
    if let Some(p) = parent_arg {
        (vec![OriginKind::Reg(p)], vec![])
    } else if let Some(t) = pin_arg {
        (vec![OriginKind::Reg(t)], vec![OriginKind::Reg(t)])
    } else {
        (vec![], vec![])
    }
}

fn merge_joined_slot(slot: &mut Option<RegState>, incoming: RegState) {
    match (&slot, &incoming) {
        (None, _) => *slot = Some(incoming),
        (Some(RegState::Plain), RegState::Owner(_) | RegState::Linear(_) | RegState::KeptSum(_)) => {
            *slot = Some(incoming);
        }
        _ => {}
    }
}

fn ensure_len(v: &mut Vec<RegState>, n: usize) {
    if v.len() < n {
        v.resize(n, RegState::Plain);
    }
}

fn build_resource_spec(
    trial: &mut Elaborated<'_>,
    r: &LoadedRoutine,
    sig: RoutineSigInfo,
    sigs: &HashMap<u64, RoutineSigInfo>,
    tags: &mut TagTable,
    code_expr: &Expr,
) -> io::Result<BuiltSpec> {
    let nparams = sig.param_modes.len();
    let mut init_state = vec![RegState::Plain; nparams];
    for (i, mode) in sig.param_modes.iter().enumerate() {
        init_state[i] = match mode {
            RParamMode::Plain => RegState::Plain,
            RParamMode::Borrow { .. } => RegState::Owner(OriginKind::Reg(i)),
            RParamMode::Consume { tag } => RegState::Linear(ObVal { tag: *tag, deps: vec![], pins: vec![] }),
            RParamMode::MergeInto { parent_reg, tag } => {
                RegState::Linear(ObVal { tag: *tag, deps: vec![OriginKind::Reg(*parent_reg)], pins: vec![] })
            }
            RParamMode::Unpin { tag } => {
                RegState::Linear(ObVal {
                    tag: *tag,
                    deps: vec![OriginKind::Forwarded(i)],
                    pins: vec![OriginKind::Forwarded(i)],
                })
            }
            RParamMode::Forward { tag } => {
                RegState::Linear(ObVal { tag: *tag, deps: vec![OriginKind::Forwarded(i)], pins: vec![] })
            }
        };
    }

    // Labels stack has exit ways at bottom: way `outs.len() - 1` at index 0, ..., way `0` at index `outs.len() - 1`,
    // so `in_index = 0` corresponds to `labels.last()` (way 0)!
    let mut labels: Vec<LabelEntry> = (0..sig.ways.len()).rev().map(LabelEntry::Exit).collect();
    let mut direct_bits = HashMap::default();
    let mut const_bools = HashMap::default();
    let mut walker = Walker {
        trial,
        arena: trial.module().arena().copy(),
        sig: &sig,
        sigs,
        tags,
        next_id: 0,
        max_reg: nparams,
        arg_origins: BTreeMap::new(),
        linear_joins: BTreeMap::new(),
        ops_at: BTreeMap::new(),
        branches_at: BTreeMap::new(),
        jumps_at: BTreeMap::new(),
    };
    walker.walk(code_expr, nparams, &mut init_state, &mut direct_bits, &mut const_bools, &mut labels)?;
    let Walker { max_reg, arg_origins, linear_joins, ops_at, branches_at, jumps_at, .. } = walker;

    Ok(BuiltSpec {
        display_name: r.display_name.clone(),
        part_expr: r.part_expr.clone(),
        sig,
        reg_bound: max_reg,
        arg_origins,
        linear_joins,
        ops_at,
        branches_at,
        jumps_at,
    })
}

// ## Heather syntax rendering for `Signature` and `ResourceSpec`

fn write_param_mode(m: &RParamMode) -> String {
    match m {
        RParamMode::Plain => "Native::Resource::ParamMode::plain".into(),
        RParamMode::Borrow { tag, reads, steady } => {
            format!("Native::Resource::ParamMode::borrow({tag}, {reads}, {steady})")
        }
        RParamMode::Consume { tag } => format!("Native::Resource::ParamMode::consume({tag})"),
        RParamMode::MergeInto { parent_reg, tag } => {
            format!("Native::Resource::ParamMode::merge_into({parent_reg}, {tag})")
        }
        RParamMode::Unpin { tag } => format!("Native::Resource::ParamMode::unpin({tag})"),
        RParamMode::Forward { tag } => format!("Native::Resource::ParamMode::forward({tag})"),
    }
}

fn write_return_mode(m: &RReturnMode) -> String {
    match m {
        RReturnMode::Plain => "Native::Resource::ReturnMode::plain".into(),
        RReturnMode::Fresh { tag } => format!("Native::Resource::ReturnMode::fresh({tag})"),
        RReturnMode::SplitFrom { parent_reg, tag } => {
            format!("Native::Resource::ReturnMode::split_from({parent_reg}, {tag})")
        }
        RReturnMode::PinOf { target_reg, tag } => {
            format!("Native::Resource::ReturnMode::pin_of({target_reg}, {tag})")
        }
        RReturnMode::Forwarded { param_reg } => {
            format!("Native::Resource::ReturnMode::forwarded({param_reg})")
        }
    }
}

fn write_signature(s: &RoutineSigInfo) -> String {
    let params = s.param_modes.iter().map(write_param_mode).collect::<Vec<_>>().join(", ");
    let ways = s
        .ways
        .iter()
        .map(|w| {
            let rets = w.iter().map(write_return_mode).collect::<Vec<_>>().join(", ");
            format!("Native::Resource::WaySpec::mk([{rets}])")
        })
        .collect::<Vec<_>>()
        .join(", ");
    format!("Native::Resource::Signature::mk([{params}], [{ways}])")
}

fn write_resource_spec(spec: &BuiltSpec) -> String {
    let sig_s = write_signature(&spec.sig);
    let op_s = if spec.ops_at.is_empty() {
        "λ _ => None".to_owned()
    } else {
        let items: Vec<String> = spec
            .ops_at
            .iter()
            .map(|(id, op)| format!("({id}, {})", op.written()))
            .collect();
        format!("Native::Resource::Bridge::op_of([{}])", items.join(", "))
    };
    let origin_s = if spec.arg_origins.is_empty() {
        "λ _ r => Native::Resource::Origin::reg(r)".to_owned()
    } else {
        let items: Vec<String> = spec
            .arg_origins
            .iter()
            .map(|((id, r), o)| format!("(({id}, {r}), {})", o.written()))
            .collect();
        format!("Native::Resource::Bridge::origin_of([{}])", items.join(", "))
    };
    let join_s = if spec.linear_joins.is_empty() {
        "λ _ => []".to_owned()
    } else {
        let items: Vec<String> = spec
            .linear_joins
            .iter()
            .map(|(id, flags)| {
                let fs = flags.iter().map(|b| if *b { "true" } else { "false" }).collect::<Vec<_>>().join(", ");
                format!("({id}, [{fs}])")
            })
            .collect();
        format!("Native::Resource::Bridge::join_of([{}])", items.join(", "))
    };
    let branch_s = if spec.branches_at.is_empty() {
        "λ _ => None".to_owned()
    } else {
        let items: Vec<String> = spec
            .branches_at
            .iter()
            .map(|(id, (yes_op, no_op))| {
                format!("({id}, ({}, {}))", yes_op.written(), no_op.written())
            })
            .collect();
        format!("Native::Resource::Bridge::branch_of([{}])", items.join(", "))
    };
    let jump_s = if spec.jumps_at.is_empty() {
        "λ _ => None".to_owned()
    } else {
        let items: Vec<String> = spec
            .jumps_at
            .iter()
            .map(|(id, op)| format!("({id}, {})", op.written()))
            .collect();
        format!("Native::Resource::Bridge::op_of([{}])", items.join(", "))
    };
    format!(
        "Native::Resource::Bridge::ResourceSpec::mk({sig_s}, 0, {}, {op_s}, {origin_s}, {join_s}, {branch_s}, {jump_s})",
        spec.reg_bound,
    )
}

// ## Diagnostic decoding for `Native::Resource::Why`

fn read_u32(bytes: &mut &[u8]) -> Option<u32> {
    let (head, tail) = bytes.split_at_checked(4)?;
    *bytes = tail;
    Some(u32::from_le_bytes(head.try_into().unwrap()))
}

fn read_origin(bytes: &mut &[u8]) -> Option<String> {
    let (&kind, tail) = bytes.split_first()?;
    *bytes = tail;
    let n = read_u32(bytes)?;
    Some(match kind {
        0 => format!("r{n}"),
        1 => format!("local #{n}"),
        2 => format!("forwarded parameter #{n}"),
        _ => format!("origin({kind}, {n})"),
    })
}

fn decode_refusal(mut bytes: &[u8], specs: &[BuiltSpec]) -> String {
    let idx = read_u32(&mut bytes).unwrap_or(0) as usize;
    let routine = specs.get(idx).map_or("routine", |s| s.display_name.as_str());
    let tag = bytes.first().copied().unwrap_or(0);
    if !bytes.is_empty() {
        bytes = &bytes[1..];
    }
    let detail = match tag {
        1 => {
            let r = read_u32(&mut bytes).unwrap_or(0);
            format!("internal resource register r{r} out of bounds")
        }
        2 => {
            let o = read_origin(&mut bytes).unwrap_or_else(|| "?".into());
            format!("linear resource {o} is not live (already consumed, closed, or uninitialized)")
        }
        3 => {
            let r = read_u32(&mut bytes).unwrap_or(0);
            format!("live linear resource in r{r} would be overwritten before being closed or consumed")
        }
        4 => {
            let r = read_u32(&mut bytes).unwrap_or(0);
            format!("linear resource in r{r} is leaked (not closed, merged, unpinned, or returned on every exit path)")
        }
        5 => {
            let r = read_u32(&mut bytes).unwrap_or(0);
            format!("linear resource state in r{r} disagrees across control-flow branches")
        }
        6 => {
            let r = read_u32(&mut bytes).unwrap_or(0);
            format!("linear resource state in r{r} is not preserved across loop iterations")
        }
        7 => {
            let o = read_origin(&mut bytes).unwrap_or_else(|| "?".into());
            let by = read_u32(&mut bytes).unwrap_or(0);
            format!("resource {o} cannot be consumed or moved while linear handle in r{by} still depends on it")
        }
        8 => {
            let o = read_origin(&mut bytes).unwrap_or_else(|| "?".into());
            let by = read_u32(&mut bytes).unwrap_or(0);
            format!("resource {o} cannot be mutated non-steadily while pinned by guard in r{by}")
        }
        9 => {
            let o = read_origin(&mut bytes).unwrap_or_else(|| "?".into());
            format!("read-only borrowed resource {o} cannot be mutated")
        }
        10 => {
            let o = read_origin(&mut bytes).unwrap_or_else(|| "?".into());
            format!("steady-borrowed resource {o} cannot be mutated non-steadily")
        }
        11 => {
            let r = read_u32(&mut bytes).unwrap_or(0);
            let j = read_u32(&mut bytes).unwrap_or(0);
            format!("returned linear resource in r{r} escapes with a dependency on local owner #{j}")
        }
        12 => {
            let child = read_u32(&mut bytes).unwrap_or(0);
            let expected = read_origin(&mut bytes).unwrap_or_else(|| "?".into());
            format!("linear handle in r{child} was merged into the wrong parent ({expected})")
        }
        13 => {
            let r = read_u32(&mut bytes).unwrap_or(0);
            format!("linear resource in r{r} has the wrong kind (merge vs unpin mismatch)")
        }
        14 => {
            let r = read_u32(&mut bytes).unwrap_or(0);
            format!("linear handle in r{r} depends on a parent or pin target and must be merged or unpinned rather than consumed")
        }
        15 => {
            let o = read_origin(&mut bytes).unwrap_or_else(|| "?".into());
            format!("resource {o} passed more than once to the same call")
        }
        16 => "linear resource signature mismatch at call or return".into(),
        17 => "routine falls through without an explicit exit".into(),
        _ => format!("resource check refused with code {tag}"),
    };
    format!("linear resource check failed in `{routine}`: {detail}")
}
