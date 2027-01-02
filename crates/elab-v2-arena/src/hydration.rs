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

/// The slots here of the constants in a stored term.
pub type Slots<'a> = dyn FnMut(u32) -> k::Result<u32> + 'a;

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
    asked: RefCell<Asked>,
}

/// The names that a module asked for, in order. While these mean the same, and
/// what is loaded is the same, the module would come out the same again.
#[derive(Clone, Default)]
struct Asked { all: heather_k1::hash::HashSet<Arc<str>>, list: Vec<Arc<str>> }

impl Asked {
    fn note(&mut self, name: &str) {
        if self.all.contains(name) { return }
        let name: Arc<str> = name.into();
        self.all.insert(name.clone());
        self.list.push(name);
    }
}

/// Before the name of a member, in [Module::asked]: which classes have one?
pub const MEMBER: &str = "*::";

impl Demand {
    fn want(&self, slot: u32) {
        if self.loaded.get(slot as usize) == Some(&false) { self.wanted.borrow_mut().insert(slot); }
    }

    /// Ask even for a name that is known. Another import could have it too,
    /// and then using it is an error.
    pub fn name(&self, name: &str) {
        self.asked.borrow_mut().note(name);
        self.offer.named(name, &mut |slot| self.want(slot))
    }

    pub fn classes_with(&self, member: &str) {
        self.asked.borrow_mut().note(&format!("{MEMBER}{member}"));
        self.offer.classes_with(member, &mut |slot| self.want(slot))
    }

    /// How to enter a name that is imported.
    pub fn access(&self, id: u32) -> Option<Access> { ((id as usize) < self.loaded.len()).then(|| self.offer.access(id)) }

    /// Merge demand recorded on a sandboxed copy back into this module.
    pub fn merge(&mut self, other: Self) {
        self.wanted.get_mut().extend(other.wanted.into_inner());
        self.searched.get_mut().extend(other.searched.into_inner());
        let asked = self.asked.get_mut();
        for name in other.asked.into_inner().list {
            asked.note(&name);
        }
    }
}

/// What the interface of a function, theorem, axiom or instance says beyond its
/// checked type.
#[derive(Debug, Clone, Default)]
pub struct Form {
    /// The parameters as written. A function whose parameters are all explicit
    /// and have no default has none here. A theorem or an axiom always has them,
    /// since its goals are named after them.
    pub params: Vec<(Mode, String)>,
    /// How many of them are generic. Dictionaries for bounds follow those.
    pub generic: usize,
    pub lends: Option<Lends>,
    pub resources: Option<ResourceSig>,
    pub instance: bool,
    /// Whether it is `priv`.
    pub private: bool,
    /// Whether it is `opaque fn` (never unfolded automatically; uses its `_eq`).
    pub opaque: bool,
    /// How far after a function the equation comes that a measure gives it.
    pub equation: Option<u32>,
    /// The symbol it was declared with, as in `fn pow as ^(…)`.
    pub notation: Option<String>,
    /// How it is called, if it is a function.
    pub called: Option<Called>,
}

/// What importers have to know about a declaration and only its elaboration
/// tells. Its module keeps this for them.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Learned {
    /// How to call a loop, which takes what it uses from around it. A name is
    /// empty if it has none.
    pub params: Vec<(Mode, String)>,
    /// What a call can leave out, by position among all parameters with the
    /// dictionaries for bounds, or among all of a constructor's.
    pub defaults: Vec<(u16, LeftOut)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeftOut {
    /// A closed function of the parameters before it.
    Value(k::Expr),
    /// This tactic proves it at each call.
    Tactic(String),
}

/// The same as a [Form] for a nominal declaration, and its names.
#[derive(Debug, Clone)]
pub struct BlockForm { members: Vec<MemberForm>, private: bool }

#[derive(Debug, Clone)]
struct MemberForm {
    name: String,
    /// How many parameters are generic. Dictionaries for bounds follow them.
    generic: usize,
    params: Vec<(Mode, String)>,
    class: bool,
    prop: bool,
    linear: bool,
    /// See [Module::type_sign].
    sign: Option<String>,
    parents: usize,
    ctors: Vec<CtorForm>,
    projections: Vec<String>,
    lends: Vec<(usize, Lends)>,
    /// Operators as written.
    operators: Vec<(String, usize)>,
    hidden: Vec<(usize, Vec<bool>)>,
    called: Vec<(usize, Vec<nominal::Argument>)>,
    prop_fields: Vec<usize>,
}

#[derive(Debug, Clone)]
struct CtorForm {
    published: String,
    name: String,
    shared: bool,
    labels: Vec<String>,
}

impl BlockForm {
    /// Read it off a nominal declaration in a namespace such as `A::B::`.
    pub fn of(ast: &s::Ast<'_>, scope: &str, id: s::DeclId) -> Self {
        let members = if let Item::Mutual(ids) = &ast[id].kind.item { ids } else { std::slice::from_ref(&id) };
        let members = members.iter().map(|&id| {
            let item = &ast[id].kind.item;
            let (Item::Inductive(h, ..) | Item::Struct(h, ..) | Item::Coinductive(h, ..)) = item else { unreachable!("not nominal") };
            let own = ast[h.name.kind];
            let mut form = MemberForm {
                name: format!("{scope}{own}"),
                generic: h.params.partition_point(|p| p.kind.generic),
                params: h.params.iter().map(|p| (p.kind.mode, ast[p.kind.name.kind].to_owned())).collect(),
                class: nominal::is_class(ast, h), prop: nominal::is_prop(ast, h), linear: nominal::is_linear(ast, h), sign: Module::notation_of(ast, h), parents: 0, ctors: vec![], projections: vec![], lends: vec![],
                operators: vec![], hidden: vec![], called: vec![], prop_fields: vec![],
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
                    let parents = nominal::parents(ast, h);
                    form.parents = parents.len();
                    form.projections = parents.iter().map(|p| p.0).chain(fs.iter().map(|f| f.kind.name.kind))
                        .map(|name| ast[name].to_owned()).collect();
                    if matches!(item, Item::Struct(..)) {
                        form.lends = fs.iter().enumerate()
                            .filter_map(|(i, f)| Some((parents.len() + i, Lends::of_field(ast, f.kind.value)?))).collect();
                        form.hidden = nominal::hidden_fields(ast, fs, parents.len());
                        form.called = nominal::called_fields(ast, fs, parents.len());
                        form.prop_fields = nominal::prop_fields(ast, fs, parents.len());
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
            form
        }).collect();
        Self { members, private: Module::modifier(ast, id) == Some("priv") }
    }

    /// Names (relative to the defining module) of members declared `linear`.
    pub fn linear_members(&self) -> impl Iterator<Item = &str> {
        self.members.iter().filter(|m| m.linear).map(|m| m.name.as_str())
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
            offer, loaded: vec![false; slots], wanted: Default::default(), searched: Default::default(), asked: Default::default(),
        });
    }

    /// Every name that this module asked its imports for.
    pub fn asked(&self) -> Vec<Arc<str>> { self.names.demand.as_ref().map(|d| d.asked.borrow().list.clone()).unwrap_or_default() }

    /// How many there are now, for [Self::take_asked].
    pub fn asked_count(&self) -> usize { self.names.demand.as_ref().map_or(0, |d| d.asked.borrow().list.len()) }

    /// Take back all but the first `count`, for an attempt that may be made again.
    pub fn take_asked(&mut self, count: usize) -> Vec<Arc<str>> {
        let Some(d) = &mut self.names.demand else { return vec![] };
        let asked = d.asked.get_mut();
        let taken: Vec<_> = asked.list.drain(count..).collect();
        for name in &taken { asked.all.remove(name); }
        taken
    }

    /// These count after all.
    pub fn restore_asked(&mut self, names: &[Arc<str>]) {
        if let Some(d) = &mut self.names.demand { for name in names { d.asked.get_mut().note(name) } }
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
            d.offer.facts(&|slot| d.loaded[slot as usize], &mut |slot| { d.want(slot); out.push(slot) });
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
        let result = f(self);
        let next = std::mem::replace(&mut self.count, end);
        if within { self.db.get_mut().close().map_err(|e| Error::kernel(e, "import slot"))?; }
        self.count = end.max(next);
        let result = result?;
        if within && next > slot as usize { self.arrived_late(slot) }
        if let Some(d) = &mut self.names.demand {
            for loaded in d.loaded.iter_mut().take(next).skip(slot as usize) { *loaded = true; }
        }
        Ok(result)
    }

    /// What importers of a declaration have to know besides its form.
    pub fn learned(&self, id: u32) -> std::result::Result<Learned, Error> {
        let params = if self.loops.contains(&id) { self.modes.get(&id) } else { None };
        let mut learned = Learned {
            params: params
                .map_or(&[][..], std::sync::Arc::as_ref)
                .iter()
                .map(|p| (p.mode, p.label().unwrap_or_default().to_owned()))
                .collect(),
            defaults: vec![],
        };
        for (i, d) in self.defaults.get(&id).into_iter().flatten().enumerate() {
            let default = if let Some(value) = d.value {
                LeftOut::Value(self.db.borrow().export(value).map_err(|e| *Error::kernel(e, "default"))?)
            } else if let Some(tactic) = &d.tactic { LeftOut::Tactic(tactic.clone()) } else { continue };
            learned.defaults.push((i as u16, default));
        }
        Ok(learned)
    }

    /// Give the parameters of an import, which have these names, their defaults.
    fn import_defaults<'n>(&mut self, id: u32, names: impl Iterator<Item = &'n str>, learned: Option<&Learned>, global: &mut Slots<'_>) -> Result<()> {
        let Some(learned) = learned.filter(|l| !l.defaults.is_empty()) else { return Ok(()) };
        let mut defaults: Vec<_> = names.map(defaults::DefaultArg::none).collect();
        for (i, default) in &learned.defaults {
            let arg = defaults.get_mut(*i as usize).ok_or("import defaults")?;
            match default {
                LeftOut::Value(x) => arg.value = Some(self.db.get_mut().import_at(x, global).map_err(|e| Error::kernel(e, "import default"))?),
                LeftOut::Tactic(name) => arg.tactic = Some(name.clone()),
            }
        }
        self.defaults.insert(id, defaults);
        Ok(())
    }
}

type HeadKey = Box<[instance::Head]>;

/// Cached calling convention (parameter modes and labels) for an imported
/// term declaration, shared across all importers via `Arc`.
#[derive(Clone, Debug)]
pub struct CachedCalling(std::sync::Arc<[Parameter]>);

/// Cached instance head keys in segment-local slot space, remapped on import
/// without creating a `solve::Arena` or running WHNF reduction again.
#[derive(Clone, Debug)]
pub struct CachedHeadKeys {
    whnf: HeadKey,
    surface: Option<HeadKey>,
}

/// Cached class-parent head keys per member of a nominal block.
#[derive(Clone, Debug)]
pub struct CachedParentKeys {
    members: Box<[Box<[HeadKey]>]>,
}

fn remap_head(h: instance::Head, map: &mut impl FnMut(u32) -> Option<u32>) -> Option<instance::Head> {
    Some(match h {
        instance::Head::Global(id) => instance::Head::Global(map(id)?),
        instance::Head::Fst(id) => instance::Head::Fst(map(id)?),
        other => other,
    })
}

fn remap_key(key: &[instance::Head], map: &mut impl FnMut(u32) -> Option<u32>) -> Option<HeadKey> {
    key.iter().map(|&h| remap_head(h, map)).collect()
}

impl CachedHeadKeys {
    pub(crate) fn from_keys(whnf: &[instance::Head], surface: Option<&[instance::Head]>) -> Self {
        Self {
            whnf: whnf.to_vec().into_boxed_slice(),
            surface: surface.map(|s| s.to_vec().into_boxed_slice()),
        }
    }

    pub fn remap(&self, map: &mut impl FnMut(u32) -> Option<u32>) -> Option<Self> {
        let whnf = remap_key(&self.whnf, map)?;
        let surface = match &self.surface {
            Some(s) => Some(remap_key(s, map)?),
            None => None,
        };
        Some(Self { whnf, surface })
    }
}

impl CachedParentKeys {
    pub(crate) fn from_members(members: Box<[Box<[HeadKey]>]>) -> Self {
        Self { members }
    }

    pub fn remap(&self, map: &mut impl FnMut(u32) -> Option<u32>) -> Option<Self> {
        let members = self.members.iter()
            .map(|parents| parents.iter().map(|k| remap_key(k, map)).collect::<Option<Box<[_]>>>())
            .collect::<Option<Box<[_]>>>()?;
        Some(Self { members })
    }
}

impl Module {
    #[allow(clippy::too_many_arguments)]
    fn finish_import_term(
        &mut self,
        id: u32,
        arity: u16,
        decl: Decl,
        name: &str,
        form: &Form,
        learned: Option<&Learned>,
        cached_keys: Option<&CachedHeadKeys>,
        cached_calling: Option<&std::sync::OnceLock<CachedCalling>>,
        global: &mut Slots<'_>,
    ) -> Result<()> {
        self.record_params(id..id + 1, arity);
        self.count = id as usize + 1;
        self.derivations.insert(id, Checked::Term(CheckedTerm { decl, univ_params: arity }));
        if let Decl::Def(_, body) = decl && !form.opaque { self.unfolds(id, body); }
        let (Decl::Axiom(ty) | Decl::Def(ty, _) | Decl::Theorem(ty, _)) = decl;
        let modes: std::sync::Arc<[Parameter]> = if let Some(cached) = cached_calling.and_then(|c| c.get()) {
            std::sync::Arc::clone(&cached.0)
        } else {
            let computed: std::sync::Arc<[Parameter]> = self.calling(form, ty).into();
            if let Some(cell) = cached_calling {
                let _ = cell.set(CachedCalling(std::sync::Arc::clone(&computed)));
            }
            computed
        };
        if form.instance {
            let (whnf_key, surface_key) = if let Some(cached) = cached_keys {
                (cached.whnf.to_vec(), cached.surface.as_ref().map(|s| s.to_vec()))
            } else {
                let (whnf_key, surface_key) = self.head_keys(ty, modes.len(), false, arity)?;
                self.imported_head_keys.insert(id, CachedHeadKeys {
                    whnf: whnf_key.clone().into_boxed_slice(),
                    surface: surface_key.as_ref().map(|s| s.clone().into_boxed_slice()),
                });
                (whnf_key, surface_key)
            };
            self.instances.insert_with_surface(whnf_key, surface_key, id, modes.iter().map(|p| p.mode).collect());
        }
        self.import_defaults(id, modes.iter().map(|p| p.label().unwrap_or("$bound")), learned, global)?;
        self.register(name, id, modes);
        if form.private { self.private.insert(id); }
        if let Some(symbol) = &form.notation { self.import_notation(symbol, id); }
        if let Some(lends) = &form.lends { self.lends.insert(id, lends.clone()); }
        if let Some(res) = &form.resources { self.resource_sigs.insert(id, res.clone()); }
        if let Some(called) = form.called { self.called.insert(id, called); }
        if let Some(after) = form.equation { self.equations.insert(id, id + after); }
        Ok(())
    }

    fn finish_import_ind<'l>(
        &mut self,
        range: std::ops::Range<u32>,
        b: &IndBlock,
        form: &BlockForm,
        cached_parents: Option<&CachedParentKeys>,
        learned: impl Fn(usize) -> Option<&'l Learned>,
        global: &mut Slots<'_>,
    ) -> Result<()> {
        let mut ctor = range.start + b.members.len() as u32;
        let mut members = Vec::with_capacity(b.members.len());
        ensure(form.members.len() == b.members.len(), "import block")?;
        if form.private { self.private.extend(range.clone()); }
        let any_parents = form.members.iter().any(|f| f.parents > 0);
        let mut captured_parents = (any_parents && cached_parents.is_none()).then(|| Vec::with_capacity(b.members.len()));
        for (mi, (f, decl)) in form.members.iter().zip(&b.members).enumerate() {
            ensure(f.ctors.len() == decl.ctors.len(), "import constructors")?;
            let params = f.expanded(b.params.len())?;
            let parents = if let Some(cached) = cached_parents.and_then(|c| c.members.get(mi)).filter(|p| p.len() == f.parents) {
                cached.iter().map(|k| k.to_vec()).collect()
            } else {
                let ty = self.db.borrow().decl_type(ctor).ok();
                // A parent is the first thing after the parameters.
                let computed: Vec<_> = (0..f.parents)
                    .map(|i| self.head_key(ty.unwrap(), b.params.len() + i, true, b.univ_params))
                    .collect::<Result<_>>()?;
                if let Some(cap) = &mut captured_parents {
                    cap.push(computed.iter().map(|k| k.clone().into_boxed_slice()).collect());
                }
                computed
            };
            ctor += decl.ctors.len() as u32;
            members.push(Member {
                name: f.name.clone(), class: f.class, prop: f.prop, linear: f.linear, parents, projections: f.projections.clone(),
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
                prop_fields: f.prop_fields.clone(),
                operators: f.operators.iter().map(|(op, i)| (self.field_operator(op, &decl.ctors[0].fields[*i]).0.to_owned(), *i)).collect(),
            });
        }
        if let Some(cap) = captured_parents {
            self.imported_parent_keys.insert(range.start, CachedParentKeys { members: cap.into_boxed_slice() });
        }
        let lends = form.members.iter().flat_map(|f| f.lends.iter().cloned()).collect();
        self.register_block(range.clone(), b, members, lends, |m, key, id, modes| { m.instances.insert(key, id, modes); });
        for (i, f) in form.members.iter().enumerate() {
            if let Some(sign) = &f.sign { self.import_notation(sign, range.start + i as u32); }
            let params = f.expanded(b.params.len())?;
            let labels = params.iter().map(|p| p.1.as_str());
            self.import_defaults(range.start + i as u32, labels.clone(), learned(i), global)?;
            // Only a record has defaults for its fields, and it stands alone.
            if i == 0 { self.import_defaults(range.start + 1, labels.chain(f.projections.iter().map(String::as_str)), learned(1).filter(|_| !f.projections.is_empty()), global)?; }
        }
        Ok(())
    }

    fn finish_import_coind<'l>(
        &mut self,
        range: std::ops::Range<u32>,
        b: &CoIndDecl,
        form: &BlockForm,
        learned: impl Fn(usize) -> Option<&'l Learned>,
        global: &mut Slots<'_>,
    ) -> Result<()> {
        let [f] = form.members.as_slice() else { return Err("import block".into()) };
        if form.private { self.private.extend(range.clone()); }
        let params = f.expanded(b.params.len())?;
        let first = range.start;
        self.import_defaults(first, params.iter().map(|p| p.1.as_str()), learned(0), global)?;
        self.register_coind(range, b, Member {
            name: f.name.clone(), class: false, prop: false, linear: false, parents: vec![], projections: f.projections.clone(),
            modes: params.iter().map(|p| if p.0 == Mode::Inst { Mode::Inst } else { Mode::Explicit }).collect(),
            labels: params.into_iter().map(|p| p.1).collect(),
            ctors: vec![], defaults: vec![], field_defaults: vec![], operators: vec![], hidden: vec![], called: vec![],
            prop_fields: vec![],
        });
        Ok(())
    }

    /// Import a declaration that was checked before, from the bytes of its
    /// checked term. `global` gives the slots here of the constants in it.
    pub fn import_term(&mut self, slot: u32, name: &str, form: &Form, learned: Option<&Learned>, bytes: &[u8],
        global: &mut Slots<'_>) -> std::result::Result<(), Error>
    {
        self.at(slot, |m| {
            let cp = m.db.get_mut().checkpoint();
            let (arity, decl) = m.db.get_mut().decode_local(bytes, global).map_err(|e| Error::kernel(e, "import term"))?;
            let kernel = trace::phase_of(trace::KERNEL, "imports");
            let id = m.db.get_mut().add_checked(cp, arity, decl, CERTIFICATE_GAS).map_err(|e| Error::kernel(e, "invalid import"))?;
            drop(kernel);
            m.finish_import_term(id, arity, decl, name, form, learned, None, None, global)
        }).map_err(|e| *e)
    }

    /// Import a declaration directly from a kernel-minted [`k1_arena::CheckedEntry`],
    /// skipping wire decoding and `FactTable` lookup. Returns `Ok(false)` when
    /// preconditions do not hold so the caller can fall back to [`Self::import_term`].
    #[allow(clippy::too_many_arguments)]
    pub fn import_verified_term(
        &mut self,
        slot: u32,
        name: &str,
        form: &Form,
        learned: Option<&Learned>,
        entry: &k1_arena::CheckedEntry,
        dep_slots: &[u32],
        cached_keys: Option<&CachedHeadKeys>,
        cached_calling: Option<&std::sync::OnceLock<CachedCalling>>,
        global: &mut Slots<'_>,
    ) -> std::result::Result<bool, Error> {
        let mut applied = false;
        self.at(slot, |m| {
            let kernel = trace::phase_of(trace::KERNEL, "imports");
            let Some((id, arity, decl)) = m.db.get_mut()
                .import_verified_term(entry, dep_slots, CERTIFICATE_GAS)
                .map_err(|e| Error::kernel(e, "invalid import"))? else
            {
                return Ok(());
            };
            drop(kernel);
            applied = true;
            m.finish_import_term(id, arity, decl, name, form, learned, cached_keys, cached_calling, global)
        }).map_err(|e| *e)?;
        Ok(applied)
    }

    /// The same for a nominal declaration. `learned` has what is known about
    /// its slots, counted from the first one.
    pub fn import_block<'l>(&mut self, slot: u32, form: &BlockForm, block: &k::Decl, learned: impl Fn(usize) -> Option<&'l Learned>,
        global: &mut Slots<'_>) -> std::result::Result<(), Error>
    {
        self.at(slot, |m| {
            let checked = omega::input(m.db.get_mut(), block, global).map_err(|e| Error::kernel(e, "import block"))?;
            match &checked {
                Checked::Block(b) => {
                    let checking = trace::phase_of(trace::KERNEL, "imports");
                    let range = m.db.get_mut().add_ind(b, GAS).map_err(|e| Error::kernel(e, "invalid import"))?;
                    drop(checking);
                    m.finish_import_ind(range, b, form, None, learned, global)?;
                }
                Checked::Coind(b) => {
                    let _kernel = trace::phase_of(trace::KERNEL, "imports");
                    let range = m.db.get_mut().add_coind(b, GAS).map_err(|e| Error::kernel(e, "invalid import"))?;
                    m.finish_import_coind(range, b, form, learned, global)?;
                }
                Checked::Term(_) => return Err("import block".into()),
            }
            m.derivations.insert(slot, checked);
            Ok(())
        }).map_err(|e| *e)
    }

    /// Import a nominal block directly from a kernel-minted [`k1_arena::CheckedEntry`],
    /// skipping `k1::Decl` traversal and `FactTable` lookup. Returns `Ok(false)` when
    /// preconditions do not hold so the caller can fall back to [`Self::import_block`].
    #[allow(clippy::too_many_arguments)]
    pub fn import_verified_block<'l>(
        &mut self,
        slot: u32,
        form: &BlockForm,
        entry: &k1_arena::CheckedEntry,
        dep_slots: &[u32],
        cached_parents: Option<&CachedParentKeys>,
        learned: impl Fn(usize) -> Option<&'l Learned>,
        global: &mut Slots<'_>,
    ) -> std::result::Result<bool, Error> {
        let mut applied = false;
        self.at(slot, |m| {
            let kernel = trace::phase_of(trace::KERNEL, "imports");
            let Some((range, blk)) = m.db.get_mut()
                .import_verified_block(entry, dep_slots, GAS)
                .map_err(|e| Error::kernel(e, "invalid import"))? else
            {
                return Ok(());
            };
            drop(kernel);
            applied = true;
            let checked = match blk {
                k1_arena::CheckedBlock::Ind(b) => {
                    m.finish_import_ind(range, &b, form, cached_parents, learned, global)?;
                    Checked::Block(b)
                }
                k1_arena::CheckedBlock::CoInd(b) => {
                    m.finish_import_coind(range, &b, form, learned, global)?;
                    Checked::Coind(b)
                }
            };
            m.derivations.insert(slot, checked);
            Ok(())
        }).map_err(|e| *e)?;
        Ok(applied)
    }

    /// Capture an opaque [`k1_arena::CheckedEntry`] and any cached instance head
    /// keys for an already-imported non-nominal slot after `Contents::check`.
    pub fn capture_verified_term(
        &self,
        slot: u32,
    ) -> Option<(k1_arena::CheckedEntry, Vec<u32>, Option<CachedHeadKeys>)> {
        self.capture_verified_own_term(slot, false)
    }

    /// Like [`Self::capture_verified_term`], with `as_axiom = true` capturing a
    /// freshly checked local `Theorem` as its downstream `Decl::Axiom` import entry.
    pub fn capture_verified_own_term(
        &self,
        slot: u32,
        as_axiom: bool,
    ) -> Option<(k1_arena::CheckedEntry, Vec<u32>, Option<CachedHeadKeys>)> {
        let (entry, deps) = self.db.borrow().capture_checked_term_for_import(slot, as_axiom)?;
        let heads = self.imported_head_keys.get(&slot).cloned();
        Some((entry, deps, heads))
    }

    /// Capture an opaque [`k1_arena::CheckedEntry`] and any cached class-parent
    /// keys for an already-imported nominal block after `Contents::check`.
    pub fn capture_verified_block(
        &self,
        slot: u32,
        width: usize,
    ) -> Option<(k1_arena::CheckedEntry, Vec<u32>, Option<CachedParentKeys>)> {
        let source = {
            let batch = self.derivations.sorted();
            let idx = batch.binary_search_by_key(&slot, |p| p.0).ok()?;
            match &batch[idx].1 {
                Checked::Block(b) => k1_arena::CheckedBlock::Ind(b.clone()),
                Checked::Coind(b) => k1_arena::CheckedBlock::CoInd(b.clone()),
                Checked::Term(_) => return None,
            }
        };
        let end = slot.checked_add(u32::try_from(width).ok()?)?;
        let (entry, deps) = self.db.borrow().capture_checked_block(slot..end, &source)?;
        let parents = self.imported_parent_keys.get(&slot).cloned();
        Some((entry, deps, parents))
    }

    /// Install generated arithmetic at its slot. The segment loader checks the
    /// batch against the pinned rows.
    pub fn import_support(&mut self, slot: u32, name: &str) -> std::result::Result<Vec<Checked>, Error> {
        self.import_support_verified(slot, name, true).map(|(batch, _)| batch)
    }

    /// Like [`Self::import_support`], allowing `!live` callers to use cached
    /// `CheckedEntry` snapshots without building theorem proof trees. Returns
    /// `(batch, used_verified)`.
    pub fn import_support_verified(&mut self, slot: u32, name: &str, live: bool) -> std::result::Result<(Vec<Checked>, bool), Error> {
        self.at(slot, |m| m.load_support(name, live)).map_err(|e| *e)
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
    fn calling(&self, &Form { ref params, generic, instance, .. }: &Form, ty: K) -> Vec<Parameter> {
        let mut modes: Vec<_> = params.iter().map(|(mode, name)| if name.is_empty() { Parameter::unnamed(*mode) } else { Parameter::named(mode.calling(), name) }).collect();
        let derived = instance && params.is_empty();
        if !derived && !params.iter().any(|p| p.0 == Mode::Annotated) { return modes }
        let db = self.db.borrow();
        let mut domains = vec![];
        let mut node = db.view(ty).unwrap();
        while node.tag == Tag::Pi {
            let [domain, rest] = pair(node).map(|x| db.view(x).unwrap());
            domains.push(domain);
            node = rest;
        }
        // `generate` takes types, and an instance for each.
        if derived { return domains.iter().map(|d| Parameter::unnamed(if d.tag == Tag::Sort { Mode::Implicit } else { Mode::Inst })).collect() }
        let excess = domains.len().saturating_sub(params.len());
        for (i, &domain) in domains.iter().enumerate().skip(generic).take(excess) {
            let (mut head, mut first, mut count) = (domain, None, 0);
            while head.tag == Tag::App {
                let [f, x] = pair(head).map(|x| db.view(x).unwrap());
                (head, first, count) = (f, Some(x), count + 1);
            }
            if head.tag != Tag::Const || !self.families.get(&head.operands[0]).is_some_and(|f| f.class) && !self.is_for_all(head.operands[0], count) { break }
            let Some(slot) = first.filter(|x| x.tag == Tag::Var).and_then(|x| i.checked_sub(x.operands[0] as usize + 1)) else { break };
            if slot >= generic || params[slot].0 != Mode::Annotated || domains[slot].tag != Tag::Sort { break }
            modes.insert(i, Parameter::unnamed(Mode::Inst));
        }
        modes
    }

    /// The instance key of what comes after `skip` domains of a type, or of the
    /// next domain.
    fn head_key(&mut self, ty: K, skip: usize, domain: bool, arity: u16) -> Result<Vec<instance::Head>> {
        self.head_keys(ty, skip, domain, arity).map(|(key, _)| key)
    }

    fn head_keys(&mut self, mut ty: K, skip: usize, domain: bool, arity: u16) -> Result<(Vec<instance::Head>, Option<Vec<instance::Head>>)> {
        for i in 0..skip + usize::from(domain) {
            let node = self.db.get_mut().view(ty).filter(|n| n.tag == Tag::Pi).ok_or("import telescope")?;
            ty = pair(node)[usize::from(i < skip)];
        }
        let mut scratch = self.scratch.take().unwrap_or_default();
        let a = &mut scratch.arena;
        a.reset();
        let keys = a.levels.fresh_args(arity).and_then(|ls| a.import(self, ty, ls, 0)).and_then(|t| a.registration_keys(self, t));
        self.scratch = Some(scratch);
        keys
    }
}
