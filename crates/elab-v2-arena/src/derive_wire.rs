//! Typed generator requests shared with the module schema reader.
use super::*;
use heather_k1_derive as builder;

#[derive(Debug)]
pub struct Request {
    pub target: String,
    pub kind: &'static str,
}

impl Request {
    pub fn name(&self) -> String { format!("{}::{}", self.target, self.kind) }

    /// The class at the type that it makes an instance of.
    pub fn instance(&self) -> Option<String> { self.class().map(|(_, class)| format!("{class}<{}>", self.target)) }

    /// That class, and where it is.
    pub(super) fn class(&self) -> Option<(&'static str, &'static str)> {
        match self.kind { "decidable_eq" => Some((HOME, "DecEq")), "show" => Some((format::HOME, "Show")), _ => None }
    }
}

pub fn request(ast: &s::Ast<'_>, root: s::DeclId) -> Result<Option<Request>> {
    let Item::Axiom(h, t) = &ast[root].kind.item else { return Ok(None) };
    if !ast.syntax.iter().any(|form| matches!(form,
        s::Surface::Generate(id) | s::Surface::GeneratorCall(id) if *id == root))
    { return Ok(None) }
    let kind = match ast[h.name.kind] {
        "decidable_eq" => "decidable_eq",
        "show" => "show",
        "ext" => "ext",
        other => return Err(tactics::err(format!("there is no generator `{other}`. There are `decidable_eq`, `show` and `ext`")).at(ast[root].span)),
    };
    let X::Path(path) = &ast[strip_wrappers(ast, *t)].kind else {
        return Err(tactics::err(format!("`{kind}` takes the name of one type")).at(ast[*t].span))
    };
    let target = path.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
    Ok(Some(Request { target, kind }))
}

// Keep the builder's normalized u64 in little-endian form in the fixed-size row.
pub fn payload(block: &k::IndBlock) -> Result<[u8; 32]> {
    let mut hash = [0; 32];
    hash[..8].copy_from_slice(&builder::target_type_hash(block).map_err(|_| "derivation target")?.to_le_bytes());
    Ok(hash)
}

/// Where the class `DecEq` is, and what goes with it.
pub(super) const HOME: &str = "std::core::bool";
const EQUALITY: &str = "std::core::equality";

#[derive(Clone)]
struct Pending {
    items: Vec<(u32, Checked)>,
    sorted: bool,
}

impl Default for Pending {
    fn default() -> Self {
        Self { items: Vec::new(), sorted: true }
    }
}

// The declarations so far. Only field types that have to be computed need them
// in the reference kernel.
#[derive(Clone, Default)]
pub(super) struct Prefix {
    pending: std::cell::RefCell<Pending>,
    /// How many of them are in `env`.
    replayed: usize,
    /// Upper bound (exclusive) on slots already replayed into `env`.
    replayed_end_slot: u32,
    env: k::Env,
}

impl Prefix {
    pub(super) fn append(&mut self, mut slot: u32, batch: &mut Vec<Checked>) {
        let p = self.pending.get_mut();
        for d in batch.drain(..) {
            let next = slot + d.width() as u32;
            if let Some(&(last, _)) = p.items.last() && last >= slot {
                p.sorted = false;
            }
            if self.replayed > 0 && slot < self.replayed_end_slot {
                (self.replayed, self.replayed_end_slot, self.env) = (0, 0, k::Env::default());
            }
            p.items.push((slot, d));
            slot = next;
        }
    }

    pub(super) fn insert(&mut self, slot: u32, d: Checked) {
        let p = self.pending.get_mut();
        if let Some(&(last, _)) = p.items.last() && last >= slot {
            p.sorted = false;
        }
        if self.replayed > 0 && slot < self.replayed_end_slot {
            (self.replayed, self.replayed_end_slot, self.env) = (0, 0, k::Env::default());
        }
        p.items.push((slot, d));
    }

    pub(super) fn sorted(&self) -> std::cell::Ref<'_, [(u32, Checked)]> {
        {
            let mut p = self.pending.borrow_mut();
            if !p.sorted {
                p.items.sort_unstable_by_key(|x| x.0);
                p.sorted = true;
            }
        }
        std::cell::Ref::map(self.pending.borrow(), |p| p.items.as_slice())
    }
}

impl Module {
    fn sync_prefix(&mut self, end: usize) -> Result<()> {
        while self.derivations.replayed < end {
            let (slot, decl) = {
                let batch = self.derivations.sorted();
                let (slot, d) = &batch[self.derivations.replayed];
                (*slot, self.reference_input(d, self.arity(*slot))?)
            };
            // Imports that nobody asked for are missing.
            self.derivations.env.leave(slot as usize);
            self.derivations.env.add(&decl, 100_000_000)?;
            self.derivations.replayed += 1;
            self.derivations.replayed_end_slot = slot.saturating_add(1);
        }
        Ok(())
    }

    pub(super) fn generate(&mut self, ast: &s::Ast<'_>, mut req: Request, accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<()> {
        let target = self.lookup(&req.target).ok_or_else(|| self.ambiguity(&req.target)
            .unwrap_or_else(|| tactics::err(format!("there is no type `{}` before this line", req.target))))?;
        req.target = self.families.get(&target).ok_or("expected inductive target")?.owner.clone();
        let name = req.name();
        self.fresh(&name)?;
        let (index, ref_decl) = {
            let batch = self.derivations.sorted();
            let index = batch.binary_search_by_key(&target, |p| p.0).map_err(|_| "expected single inductive family")?;
            let decl = self.reference_input(&batch[index].1, self.arity(target))?;
            (index, decl)
        };
        let k::Decl::IndBlock(mut block) = ref_decl else { return Err("expected inductive target".into()) };
        let payload_hash = payload(&block)?;
        if req.kind == "show" {
            let id = self.generate_show(ast, &req, target, &block, accept, scratch)?;
            self.note_generated(req, id, payload_hash);
            return Ok(())
        }
        let mut univ_params = block.univ_params;
        let params = block.params.len();
        let refused = |m: &Self, e| m.refused(&req, target, params, e);
        let mut instance = None;
        let (id, decl) = if req.kind == "ext" {
            self.settled()?;
            let input = builder::ArenaTarget { id: target, block: &block };
            let mut derived = builder::derive_ext_arena(self.db.get_mut(), input, None, GAS);
            if matches!(derived, Err(builder::Error::UnsupportedField(_))) {
                // Fields can only reference globals preceding their block.
                self.sync_prefix(index)?;
                derived = builder::derive_ext_arena(self.db.get_mut(), input, Some(&self.derivations.env), GAS);
            }
            derived
        } else {
            block = builder::small(&block).map_err(|e| refused(self, e))?;
            univ_params = 0;
            let types = builder::field_types(&block).map_err(|e| refused(self, e))?;
            let equality = self.equality(ast, target, &block, types, scratch)?;
            self.settled()?;
            let input = builder::ArenaTarget { id: target, block: &block };
            instance = Some((equality.key, equality.modes));
            builder::derive_decidable_eq_arena(self.db.get_mut(), input, &equality.known, equality.class, GAS)
        }.map_err(|e| refused(self, e))?;
        self.record_params(id..id + 1, univ_params);
        self.count = id as usize + 1;
        if let Decl::Def(_, body) = decl { self.unfolds(id, body); }
        let modes = instance.map_or_else(Vec::new, |(key, modes)| {
            self.add_instance(key, id, modes.iter().map(|p| p.mode).collect());
            modes
        });
        self.register(&name, id, modes);
        self.note_generated(req, id, payload_hash);
        accept(Checked::Term(CheckedTerm { decl, univ_params }));
        Ok(())
    }

    fn note_generated(&mut self, req: Request, id: u32, payload_hash: [u8; 32]) {
        self.delta.entries.push(registry::RegistryRow {
            table: format!("derive::{}", req.kind), head: req.target,
            decl_id: id, priority: 0, payload_hash,
        });
    }

    /// How a message calls a field of a type with `params` parameters.
    pub(super) fn field_of(&self, target: u32, params: usize, (ctor, field): builder::Place) -> String {
        let family = &self.families[&target];
        let ctor = target + 1 + ctor as u32;
        let label = family.projections.get(field).map(String::as_str)
            .or_else(|| family.part(ctor, params + field));
        let owner = self.global_name(if family.eta { target } else { ctor });
        match label {
            Some(name) => format!("the field `{name}` of `{owner}`"),
            None => format!("field {} of `{owner}`", field + 1),
        }
    }

    pub(super) fn refused(&self, req: &Request, target: u32, params: usize, e: builder::Error) -> Box<Error> {
        use builder::Error as E;
        let name = &req.target;
        let field = |place| self.field_of(target, params, place);
        let why = match e {
            E::Kernel(k) => return Error::kernel(k, "K1 rejected what `generate` made"),
            E::FunctionField(at) => format!("{} is a function", field(at)),
            E::DependentField(at) => format!("the type of {} mentions another field", field(at)),
            E::UnsupportedField(at) => format!("the type of {} isn't supported", field(at)),
            E::Mutual => format!("`{name}` is declared together with other types"),
            E::Indexed => format!("`{name}` is a family with an index"),
            E::Parameters => format!("`{name}` has a parameter that isn't a type, or more than 8"),
            E::TooLarge => format!("`{name}` has more than 64 constructors, or one with more than 16 fields"),
            E::NotStruct => format!("`{name}` isn't a struct"),
            E::NotInductive(_) => format!("`{name}` isn't an inductive type or a struct"),
        };
        tactics::err(format!("`{}` can't be generated for this type: {why}", req.kind))
    }

    /// What the generated comparison of two values takes from the instances in
    /// scope. The new instance needs one for each parameter of the type.
    fn equality(&self, ast: &s::Ast<'_>, target: u32, block: &k::IndBlock, types: Vec<Vec<Option<k::Expr>>>, scratch: &mut Scratch) -> Result<Equality> {
        let constant = |home, name| {
            let id = self.library(home, name).ok_or_else(|| tactics::err(format!("this needs `{name}` from `{home}`. Add `import std::core;`")))?;
            ensure(self.arity(id) == 0, "class of small types")?;
            Ok::<_, Box<Error>>(id)
        };
        let (class, bool) = (constant(HOME, "DecEq")?, constant(HOME, "Bool")?);
        let position = self.families.get(&class).and_then(|f| f.projections.iter().position(|p| p == "eq_bit"));
        // A record has its constructor before the projections.
        let test = class + 2 + position.ok_or("`DecEq` has no `eq_bit`")? as u32;
        let truth = self.families.get(&bool).ok_or("`Bool` isn't an inductive type")?;
        let class = builder::Class {
            class, test, cases: constant(EQUALITY, "DecEq::cases")?, of: constant(EQUALITY, "DecEq::of")?,
            bool, yes: truth.two_valued(true), no: truth.two_valued(false), both: constant(HOME, "Bool::and")?,
        };
        let Scratch { arena, ctx, children, .. } = scratch;
        arena.reset();
        ctx.clear();
        let mut el = Elab::new(ast, self, arena, ctx, children);
        let class_at = |el: &mut Elab<'_, '_>, ty: E| {
            let level = el.carrier_level(ty, 0)?;
            let sort = el.a.put(Sort(level))?;
            Ok::<_, Box<Error>>((el.library_call(HOME, "DecEq", &[(ty, sort)], true)?.0, sort, level))
        };
        let n = block.params.len();
        let given = self.modes.get(&target).map_or(&[][..], Vec::as_slice);
        let mut modes = vec![];
        for (i, dom) in block.params.iter().enumerate() {
            let k::Node::Sort(_) = &**dom else { return Err(self.refused(&Request { target: self.global_name(target), kind: "decidable_eq" }, target, n, builder::Error::Parameters)) };
            let label = given.get(i).and_then(Parameter::label);
            let dom = el.a.proof(self, dom, &mut HashMap::default(), 0)?;
            el.ctx.push((label.and_then(|x| ast.symbols.iter().position(|s| *s == x)).map(|i| SymId(i as u32)), dom));
            modes.push(label.map_or(Parameter::unnamed(Mode::Implicit), |x| Parameter::named(Mode::Implicit, x)));
            let ty = el.a.put(Var(0))?;
            let (dictionary, ..) = class_at(&mut el, ty)?;
            el.locals.push(el.ctx.len());
            el.ctx.push((None, dictionary));
            modes.push(Parameter::unnamed(Mode::Inst));
        }
        // After each parameter comes its dictionary.
        let actual = (0..n).map(|i| el.a.put(Var((2 * (n - i) - 1) as u32))).collect::<Result<Vec<_>>>()?;
        let levels = (0..block.univ_params).map(|_| el.a.levels.put(k::LevelExpr::zero())).collect::<Result<_>>()?;
        let levels = el.a.levels.list(levels)?;
        let own = el.a.put(Global(target, levels))?;
        let own = el.a.apply(own, &actual)?;
        let (goal, ..) = class_at(&mut el, own)?;
        let key = el.a.key(self, goal)?;
        let mut found: HashMap<k::Expr, builder::Compared> = HashMap::default();
        let mut known = vec![];
        for (i, row) in types.into_iter().enumerate() {
            let mut fields = vec![];
            for (j, ty) in row.into_iter().enumerate() {
                let Some(e) = ty else { fields.push(None); continue };
                if let Some(same) = found.get(&e) { fields.push(Some(same.clone())); continue }
                let ty = el.a.proof(self, &e, &mut HashMap::default(), 0)?;
                let ty = el.a.instantiate(ty, &actual)?;
                let (goal, _, level) = class_at(&mut el, ty)?;
                let dictionary = el.algebra_instance(goal).map_err(|e| if e.message == instance::NONE || e.message == instance::DEEP {
                    let shown = el.format_local(ty, el.ctx.len());
                    tactics::err(format!("{} can't be compared: there is no instance of `DecEq<{shown}>`", self.field_of(target, n, (i, j))))
                } else { e })?;
                let at = [ty, dictionary];
                let mut part = |id| {
                    let f = el.a.put(Global(id, 0))?;
                    let f = el.a.apply(f, &at)?;
                    let f = el.a.zonk(f)?;
                    el.a.kernel_expr(f, &mut HashMap::default(), 0)
                };
                let (test, cases) = (part(class.test)?, part(class.cases)?);
                let compared = builder::Compared { level: el.a.levels.closed(level)?, test, cases };
                found.insert(e, compared.clone());
                fields.push(Some(compared));
            }
            known.push(fields);
        }
        Ok(Equality { known, class, key, modes })
    }
}

struct Equality {
    known: builder::Comparisons,
    class: builder::Class,
    key: Vec<instance::Head>,
    modes: Vec<Parameter>,
}
