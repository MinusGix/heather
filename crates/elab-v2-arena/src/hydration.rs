//! Imports on demand. A driver numbers every slot that a module can import, and
//! loads only some of them. The others stay vacant. When elaboration asks for a
//! name or an instance that is vacant, nothing is published. The driver loads
//! what was asked for and elaborates that one declaration again.
//!
//! Loaded slots have the numbers they would have if everything was loaded. So
//! the order in which they arrive has no influence on what is elaborated.
use super::*;
use k1_arena::{ExprId as K, Tag, check::FieldDecl};
use nominal::{Member, Shape};
use std::{cell::RefCell, collections::BTreeSet, sync::Arc};

/// Something that was asked for is still to come, and then this starts again.
pub(super) const VACANT: &str = "an import isn't loaded yet";

/// Everything a module can import, by slot.
pub trait Imports: Send + Sync {
    /// The slots that a name could mean here, apart from private ones. The
    /// name can start with a module path.
    fn named(&self, name: &str, found: &mut dyn FnMut(u32));
    /// The instances that a search for this class and these heads could try.
    fn instances(&self, key: &[String], found: &mut dyn FnMut(u32));
    /// The classes that have an operation or a law with this name.
    fn classes_with(&self, _member: &str, _found: &mut dyn FnMut(u32)) {}
    /// The theorems for `omega` whose terms have only names that are loaded.
    fn facts(&self, _loaded: &dyn Fn(u32) -> bool, _found: &mut dyn FnMut(u32)) {}
    fn has_facts(&self) -> bool { false }
    /// How the module sees a slot.
    fn access(&self, slot: u32) -> Access;
}

#[derive(Clone)]
pub(super) struct Demand {
    offer: Arc<dyn Imports>,
    loaded: Vec<bool>,
    wanted: RefCell<BTreeSet<u32>>,
    searched: RefCell<heather_k1::hash::HashSet<Vec<instance::Head>>>,
    /// Nothing from this slot on exists. An import can't mean what comes after it.
    end: u32,
}

impl Demand {
    fn want(&self, slot: u32) {
        if slot < self.end && self.loaded.get(slot as usize) == Some(&false) { self.wanted.borrow_mut().insert(slot); }
    }

    /// Ask even for a name that is known. Another import could have it too,
    /// and then using it is an error.
    pub fn name(&self, name: &str) { self.offer.named(name, &mut |slot| self.want(slot)) }

    pub fn classes_with(&self, member: &str) { self.offer.classes_with(member, &mut |slot| self.want(slot)) }

    /// How to enter a name that is imported.
    pub fn access(&self, id: u32) -> Option<Access> { ((id as usize) < self.loaded.len()).then(|| self.offer.access(id)) }
}

/// What the interface of a function, theorem, axiom or instance says beyond its
/// checked type.
#[derive(Debug, Clone, Default)]
pub struct Form {
    /// The parameters as written, unless all of them are explicit. A theorem
    /// always has them, since its goals are named after them.
    pub params: Vec<(Mode, String)>,
    /// How many of them are generic. Dictionaries for bounds follow those.
    pub generic: usize,
    pub lends: Option<Lends>,
    pub instance: bool,
    /// Whether it is `priv`.
    pub private: bool,
    /// The tactics that prove parameters which a call leaves out. All of the
    /// parameters are listed then.
    pub tactics: Vec<(usize, String)>,
    /// The symbol it was declared with, as in `fn pow as ^(…)`.
    pub notation: Option<String>,
}

/// The same for a nominal declaration, and its names.
#[derive(Debug, Clone)]
pub struct BlockForm { members: Vec<MemberForm>, private: bool }

#[derive(Debug, Clone)]
struct MemberForm {
    name: String,
    /// How many parameters are generic. Dictionaries for bounds follow them.
    generic: usize,
    params: Vec<(Mode, String)>,
    class: bool,
    parents: usize,
    ctors: Vec<CtorForm>,
    projections: Vec<String>,
    lends: Vec<(usize, Lends)>,
    /// Operators as written.
    operators: Vec<(String, usize)>,
    hidden: Vec<(usize, Vec<bool>)>,
    called: Vec<(usize, Vec<nominal::Argument>)>,
}

#[derive(Debug, Clone)]
struct CtorForm {
    published: String,
    name: String,
    shared: bool,
    labels: Vec<String>,
}

impl BlockForm {
    /// Read it off a declaration in a namespace such as `A::B::`. Default
    /// arguments have to be elaborated, so there is no form with them.
    pub fn of(ast: &s::Ast<'_>, scope: &str, id: s::DeclId) -> Option<Self> {
        let members = if let Item::Mutual(ids) = &ast[id].kind.item { ids } else { std::slice::from_ref(&id) };
        let default = |i: Index| ast.defaults.iter().any(|d| d.0 == i);
        members.iter().map(|&id| {
            let item = &ast[id].kind.item;
            let (Item::Inductive(h, ..) | Item::Struct(h, ..) | Item::Coinductive(h, ..)) = item else { return None };
            if h.params.iter().any(|p| default(p.kind.ty)) { return None }
            let own = ast[h.name.kind];
            let mut form = MemberForm {
                name: format!("{scope}{own}"),
                generic: h.params.partition_point(|p| p.kind.generic),
                params: h.params.iter().map(|p| (p.kind.mode, ast[p.kind.name.kind].to_owned())).collect(),
                class: nominal::is_class(ast, h), parents: 0, ctors: vec![], projections: vec![], lends: vec![],
                operators: vec![], hidden: vec![], called: vec![],
            };
            match item {
                Item::Inductive(_, _, cs) => form.ctors.extend(cs.iter().map(|c| {
                    let (name, shared) = (ast[c.kind.name.kind].to_owned(), ast.shares_name(c.kind.name));
                    CtorForm {
                        published: if shared { format!("{scope}{own}::{name}") } else { format!("{scope}{name}") },
                        name, shared, labels: c.kind.params.iter().map(|p| ast[p.kind.name.kind].to_owned()).collect(),
                    }
                })),
                Item::Struct(_, _, fs) | Item::Coinductive(_, _, fs) => {
                    if fs.iter().any(|f| default(f.kind.value)) { return None }
                    let parents = nominal::parents(ast, h);
                    form.parents = parents.len();
                    form.projections = parents.iter().map(|p| p.0).chain(fs.iter().map(|f| f.kind.name.kind))
                        .map(|name| ast[name].to_owned()).collect();
                    if matches!(item, Item::Struct(..)) {
                        form.lends = fs.iter().enumerate()
                            .filter_map(|(i, f)| Some((parents.len() + i, Lends::of_field(ast, f.kind.value)?))).collect();
                        form.hidden = nominal::hidden_fields(ast, fs, parents.len());
                        form.called = nominal::called_fields(ast, fs, parents.len());
                        form.operators = ast.syntax.iter().filter_map(|note| {
                            let s::Surface::Alias(name, op) = note else { return None };
                            let i = fs.iter().position(|f| f.kind.name.span == name.span)?;
                            Some((ast[op.kind].to_owned(), parents.len() + i))
                        }).collect();
                        form.ctors.push(CtorForm { published: format!("{scope}{own}::mk"), name: "mk".to_owned(), shared: true, labels: form.projections.clone() });
                    }
                }
                _ => unreachable!(),
            }
            Some(form)
        }).collect::<Option<_>>().map(|members| Self { members, private: Module::modifier(ast, id) == Some("priv") })
    }
}

// The two parts of a product or an application.
fn pair(node: k1_arena::Node) -> [K; 2] {
    let mut parts = node.children();
    [parts.next().unwrap(), parts.next().unwrap()]
}

impl MemberForm {
    /// The parameters with the dictionaries for bounds, for `count` in all.
    fn expanded(&self, count: usize) -> Result<Vec<(Mode, String)>> {
        let extra = count.checked_sub(self.params.len()).ok_or("import parameters")?;
        let mut params = self.params.clone();
        params.splice(self.generic..self.generic, (0..extra).map(|_| (Mode::Inst, "$bound".to_owned())));
        Ok(params)
    }
}

impl Module {
    /// Start `module` with its imports numbered and none of them loaded. `runs`
    /// has the first slot of each stretch from one module.
    pub fn expect(&mut self, module: &str, runs: Vec<(u32, String)>, slots: usize, offer: Arc<dyn Imports>) {
        assert!(self.is_empty());
        self.names.expect(module, runs, Demand {
            offer, loaded: vec![false; slots], wanted: Default::default(), searched: Default::default(), end: slots as u32,
        });
    }

    /// Begin the module's own declarations, after all slots of imports.
    pub fn begin(&mut self) {
        let slots = self.names.demand.as_ref().map_or(self.count, |d| d.loaded.len());
        self.db.get_mut().leave(slots as u32);
        self.count = slots;
        self.names.begin(slots as u32);
        self.take_registry();
    }

    /// The slots that elaboration asked for since the last call.
    pub fn take_wanted(&mut self) -> BTreeSet<u32> {
        self.names.demand.as_ref().map(|d| d.wanted.take()).unwrap_or_default()
    }

    /// The theorems that `omega` can use. It asks for those that aren't loaded.
    pub(super) fn facts(&self) -> Vec<u32> {
        let mut out = vec![];
        if let Some(d) = &self.names.demand {
            d.offer.facts(&|slot| d.loaded[slot as usize], &mut |slot| if slot < d.end { d.want(slot); out.push(slot) });
        }
        out.extend(&self.registrations.facts);
        out
    }

    pub(super) fn has_facts(&self) -> bool {
        !self.registrations.facts.is_empty() || self.names.demand.as_ref().is_some_and(|d| d.offer.has_facts())
    }

    /// Call this before publishing. Something that is still vacant could give
    /// the declaration another meaning.
    pub(super) fn settled(&self) -> Result<()> { ensure(!self.lacks_import(), VACANT) }

    /// Whether the declaration asked for an import, so that it begins again.
    pub(super) fn lacks_import(&self) -> bool { self.names.demand.as_ref().is_some_and(|d| !d.wanted.borrow().is_empty()) }

    pub(super) fn on_demand(&self) -> bool { self.names.demand.is_some() }

    pub(super) fn request_instances(&self, key: &[instance::Head]) {
        let Some(d) = &self.names.demand else { return };
        if d.searched.borrow().contains(key) { return }
        d.searched.borrow_mut().insert(key.to_vec());
        let key: Vec<_> = key.iter().map(|&h| self.head_name(h)).collect();
        d.offer.instances(&key, &mut |slot| d.want(slot));
    }

    pub(super) fn is_vacant(&self, id: u32) -> bool { self.db.borrow().is_vacant(id) }

    /// Do something that publishes at `slot`, which is vacant or comes next.
    fn at<T>(&mut self, slot: u32, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let end = self.count;
        let within = (slot as usize) < end;
        if within { self.db.get_mut().open(slot).map_err(|e| Error::kernel(e, "import slot"))? } else { self.db.get_mut().leave(slot) }
        self.count = slot as usize;
        let outer = self.names.demand.as_mut().map(|d| (std::mem::replace(&mut d.end, slot), d.searched.take()));
        let result = f(self);
        if let (Some(d), Some((end, searched))) = (&mut self.names.demand, outer) { (d.end, d.searched) = (end, searched.into()); }
        let next = std::mem::replace(&mut self.count, end);
        if within { self.db.get_mut().close().map_err(|e| Error::kernel(e, "import slot"))?; }
        self.count = end.max(next);
        let result = result?;
        if next < self.count { self.arrived_late(slot) }
        if let Some(d) = &mut self.names.demand {
            for loaded in d.loaded.iter_mut().take(next).skip(slot as usize) { *loaded = true; }
        }
        Ok(result)
    }

    /// Import a declaration that was checked before, from its checked term.
    pub fn import_term(&mut self, slot: u32, name: &str, form: &Form,
        decode: impl FnOnce(&mut k1_arena::Arena) -> k::Result<(u16, Decl)>) -> std::result::Result<(), Error>
    {
        self.at(slot, |m| {
            let cp = m.db.get_mut().checkpoint();
            let (arity, decl) = decode(m.db.get_mut()).map_err(|e| Error::kernel(e, "import term"))?;
            let _kernel = trace::phase_of(trace::KERNEL, "imports");
            let id = m.db.get_mut().add_checked(cp, arity, decl, CERTIFICATE_GAS).map_err(|e| Error::kernel(e, "invalid import"))?;
            m.record_params(id..id + 1, arity);
            m.count = id as usize + 1;
            m.derivations.insert(id, Checked::Term(CheckedTerm { decl, univ_params: arity }));
            if let Decl::Def(_, body) = decl { m.unfolds(id, body); }
            let (Decl::Axiom(ty) | Decl::Def(ty, _) | Decl::Theorem(ty, _)) = decl;
            let modes = m.calling(form, ty);
            if form.instance {
                let key = m.head_key(ty, modes.len(), false, arity)?;
                m.instances.insert(key, id, modes.iter().map(|p| p.mode).collect());
            }
            if !form.tactics.is_empty() {
                let bounds = modes.len() - form.params.len();
                let mut defaults: Vec<_> = form.params.iter().map(|p| defaults::DefaultArg::none(&p.1)).collect();
                for (i, tactic) in &form.tactics { defaults[*i].tactic = Some(tactic.clone()); }
                defaults.splice(form.generic..form.generic, (0..bounds).map(|_| defaults::DefaultArg::none("$bound")));
                m.defaults.insert(id, defaults);
            }
            m.register(name, id, modes);
            if form.private { m.private.insert(id); }
            if let Some(symbol) = &form.notation { m.import_notation(symbol, id); }
            if let Some(lends) = &form.lends { m.lends.insert(id, lends.clone()); }
            Ok(())
        }).map_err(|e| *e)
    }

    /// Import a nominal declaration that was checked before. `global` gives the
    /// slots here of the constants in it.
    pub fn import_block(&mut self, slot: u32, form: &BlockForm, block: &k::Decl,
        global: &mut dyn FnMut(u32) -> k::Result<u32>) -> std::result::Result<(), Error>
    {
        self.at(slot, |m| {
            let checked = omega::input(m.db.get_mut(), block, global).map_err(|e| Error::kernel(e, "import block"))?;
            match &checked {
                Checked::Block(b) => {
                    let checking = trace::phase_of(trace::KERNEL, "imports");
                    let range = m.db.get_mut().add_ind(b, GAS).map_err(|e| Error::kernel(e, "invalid import"))?;
                    drop(checking);
                    let mut ctor = range.start + b.members.len() as u32;
                    let mut members = vec![];
                    ensure(form.members.len() == b.members.len(), "import block")?;
                    if form.private { m.private.extend(range.clone()); }
                    for (f, decl) in form.members.iter().zip(&b.members) {
                        ensure(f.ctors.len() == decl.ctors.len(), "import constructors")?;
                        let params = f.expanded(b.params.len())?;
                        let ty = m.db.borrow().decl_type(ctor).ok();
                        // A parent is the first thing after the parameters.
                        let parents = (0..f.parents).map(|i| m.head_key(ty.unwrap(), b.params.len() + i, true, b.univ_params))
                            .collect::<Result<_>>()?;
                        ctor += decl.ctors.len() as u32;
                        members.push(Member {
                            name: f.name.clone(), class: f.class, parents, projections: f.projections.clone(),
                            modes: params.iter().map(|p| if p.0 == Mode::Inst { Mode::Inst } else { Mode::Explicit }).collect(),
                            labels: params.into_iter().map(|p| p.1).collect(),
                            ctors: f.ctors.iter().zip(&decl.ctors).map(|(f, c)| (f.published.clone(), Shape {
                                name: f.name.clone(), shared: f.shared, fields: c.fields.len(), labels: f.labels.clone(),
                                children: c.fields.iter().enumerate().filter_map(|(i, x)| match x {
                                    FieldDecl::Rec { member, tele, .. } => Some((i, *member, tele.len())),
                                    FieldDecl::Plain(_) => None,
                                }).collect(),
                            })).collect(),
                            defaults: vec![], field_defaults: vec![], hidden: f.hidden.clone(), called: f.called.clone(),
                            operators: f.operators.iter().map(|(op, i)| (m.field_operator(op, &decl.ctors[0].fields[*i]).0.to_owned(), *i)).collect(),
                        });
                    }
                    let lends = form.members.iter().flat_map(|f| f.lends.iter().cloned()).collect();
                    m.register_block(range, b, members, lends, |m, key, id, modes| { m.instances.insert(key, id, modes); });
                }
                Checked::Coind(b) => {
                    let _kernel = trace::phase_of(trace::KERNEL, "imports");
                    let range = m.db.get_mut().add_coind(b, GAS).map_err(|e| Error::kernel(e, "invalid import"))?;
                    let [f] = form.members.as_slice() else { return Err("import block".into()) };
                    let params = f.expanded(b.params.len())?;
                    m.register_coind(range, b, Member {
                        name: f.name.clone(), class: false, parents: vec![], projections: f.projections.clone(),
                        modes: params.iter().map(|p| if p.0 == Mode::Inst { Mode::Inst } else { Mode::Explicit }).collect(),
                        labels: params.into_iter().map(|p| p.1).collect(),
                        ctors: vec![], defaults: vec![], field_defaults: vec![], operators: vec![], hidden: vec![], called: vec![],
                    });
                }
                Checked::Term(_) => return Err("import block".into()),
            }
            m.derivations.insert(slot, checked);
            Ok(())
        }).map_err(|e| *e)
    }

    /// Import a declaration by elaborating it again as part of its own module,
    /// where it saw the slots that `scope` opens.
    pub fn import_source(&mut self, slot: u32, module: &str, scope: impl Fn(u32) -> Access, ast: &mut s::Ast<'_>,
        accept: impl FnMut(Checked)) -> std::result::Result<(), Error>
    {
        self.at(slot, |m| {
            let client = m.names.visit(module, scope);
            let result = m.extend_in_place(ast, true, accept);
            m.names.leave(client);
            result.map_err(Box::new)
        }).map_err(|e| *e)
    }

    /// Install generated arithmetic at its slot. The segment loader checks the
    /// batch against the pinned rows.
    pub fn import_support(&mut self, slot: u32, name: &str) -> std::result::Result<Vec<Checked>, Error> {
        self.at(slot, |m| m.load_support(name)).map_err(|e| *e)
    }

    /// Give an operator its meaning, from the class at a slot.
    pub fn import_designation(&mut self, row: &registry::DesignationRow, class: u32) -> std::result::Result<(), Error> {
        let method = row.method_sym.rsplit("::").next().unwrap();
        if !self.families.get(&class).is_some_and(|f| f.projections.iter().any(|p| p == method)) {
            return Err("unknown designation method".into());
        }
        let (op, _) = Self::linked_operator(row).ok_or("unknown designation")?;
        self.links.insert(op.into(), (class, method.into()));
        Ok(())
    }

    // The checked type already has the dictionaries that follow the generics
    // for their bounds. Only the domains of a class at one of those are such.
    fn calling(&self, &Form { ref params, generic, .. }: &Form, ty: K) -> Vec<Parameter> {
        let mut modes: Vec<_> = params.iter().map(|(mode, name)| Parameter::named(mode.calling(), name)).collect();
        if !params.iter().any(|p| p.0 == Mode::Annotated) { return modes }
        let db = self.db.borrow();
        let mut domains = vec![];
        let mut node = db.view(ty).unwrap();
        while node.tag == Tag::Pi {
            let [domain, rest] = pair(node).map(|x| db.view(x).unwrap());
            domains.push(domain);
            node = rest;
        }
        let excess = domains.len().saturating_sub(params.len());
        for (i, &domain) in domains.iter().enumerate().skip(generic).take(excess) {
            let (mut head, mut first) = (domain, None);
            while head.tag == Tag::App {
                let [f, x] = pair(head).map(|x| db.view(x).unwrap());
                (head, first) = (f, Some(x));
            }
            if head.tag != Tag::Const || !self.families.get(&head.operands[0]).is_some_and(|f| f.class) { break }
            let Some(slot) = first.filter(|x| x.tag == Tag::Var).and_then(|x| i.checked_sub(x.operands[0] as usize + 1)) else { break };
            if slot >= generic || params[slot].0 != Mode::Annotated || domains[slot].tag != Tag::Sort { break }
            modes.insert(i, Parameter::unnamed(Mode::Inst));
        }
        modes
    }

    /// The instance key of what comes after `skip` domains of a type, or of the
    /// next domain.
    fn head_key(&mut self, mut ty: K, skip: usize, domain: bool, arity: u16) -> Result<Vec<instance::Head>> {
        for i in 0..skip + usize::from(domain) {
            let node = self.db.get_mut().view(ty).filter(|n| n.tag == Tag::Pi).ok_or("import telescope")?;
            ty = pair(node)[usize::from(i < skip)];
        }
        let mut scratch = self.scratch.take().unwrap_or_default();
        let a = &mut scratch.arena;
        a.reset();
        let key = a.levels.fresh_args(arity).and_then(|ls| a.import(self, ty, ls, 0)).and_then(|t| a.key(self, t));
        self.scratch = Some(scratch);
        key
    }
}
