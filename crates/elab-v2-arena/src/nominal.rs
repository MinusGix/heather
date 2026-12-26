//! Small indexed inductives and nominal records with primitive projections.
use super::*;
use k1_arena::check::{CtorDecl, FieldDecl, IndDecl};

enum Field {
    Plain(E),
    Recursive(u16, Vec<E>, Vec<E>),
}

impl Family {
    pub(super) fn saturated_constructor(&self, ctor: u32, params: usize, fields: usize) -> bool {
        self.indices == 0 && params == self.params.len() && params != 0
            && ctor.checked_sub(self.first_ctor).and_then(|i| self.ctors.get(i as usize))
                .is_some_and(|c| c.fields == fields && (!self.projections.is_empty() || !c.children.is_empty()))
    }

    /// Whether `fields` arguments fill this constructor.
    pub(super) fn takes(&self, ctor: u32, fields: usize) -> bool {
        ctor.checked_sub(self.first_ctor).and_then(|i| self.ctors.get(i as usize)).is_some_and(|c| c.fields == fields)
    }

    pub(super) fn argument(&self, ctor: u32, name: &str) -> Option<usize> {
        let shape = self.ctors.get(ctor.checked_sub(self.first_ctor)? as usize)?;
        shape.labels.iter().position(|s| s == name).map(|i| self.params.len() + i)
            .or_else(|| self.params.iter().position(|s| s == name))
    }

    /// The name of an argument of a constructor.
    pub(super) fn part(&self, ctor: u32, at: usize) -> Option<&str> {
        let shape = self.ctors.get(ctor.checked_sub(self.first_ctor)? as usize)?;
        Some(shape.labels.get(at.checked_sub(self.params.len())?)?)
    }

    // Angle arguments have already occupied the leading uniform slots.
    pub(super) fn selects_field(&self, name: &str, occupied: usize) -> bool {
        self.projections.iter().any(|s| s == name)
            && !self.params.iter().skip(occupied).any(|s| s == name)
    }

    pub(super) fn named_constructor(&self, name: &str) -> Option<u32> {
        self.ctors.iter().position(|c| c.name == name).map(|i| self.first_ctor + i as u32)
    }

    pub(super) fn first_constructor(&self) -> u32 { self.first_ctor }
    pub(super) fn constructor_count(&self) -> usize { self.ctors.len() }
    /// All types that are defined together with this one, itself included.
    pub(super) fn block(&self) -> std::ops::Range<u32> { self.first..self.first + self.members }
    /// Whether no other type is defined together with this one.
    pub(super) fn alone(&self) -> bool { !self.co && self.members == 1 }

    /// The constructors of a type that isn't recursive.
    pub(super) fn plain_constructors(&self) -> Option<Vec<u32>> {
        (self.alone() && self.ctors.iter().all(|c| c.children.is_empty())).then(|| (0..self.ctors.len() as u32).map(|i| self.first_ctor + i).collect())
    }

    /// The fields of a constructor that a match recurs on, each with how many
    /// arguments it takes first.
    pub(super) fn children_of(&self, k: usize) -> Vec<(usize, usize)> {
        self.ctors[k].children.iter().map(|&(field, _, arity)| (field, arity)).collect()
    }

    /// How much an arm of a match gets: the fields, and the results for the children.
    pub(super) fn inputs_of(&self, k: usize) -> usize { self.ctors[k].fields + self.ctors[k].children.len() }

    pub(super) fn has_constructor(&self, id: u32) -> bool {
        id.checked_sub(self.first_ctor).is_some_and(|i| (i as usize) < self.ctors.len())
    }

    /// Whether it is one type without indices whose values are finite trees.
    pub(super) fn is_plain(&self) -> bool {
        !self.co && self.members == 1 && self.indices == 0 && self.ctors.iter().all(|c| c.children.iter().all(|c| c.2 == 0))
    }
    pub(super) fn has_index(&self) -> bool { !self.co && self.members == 1 && self.indices == 1 && self.ctors.iter().all(|c| c.children.iter().all(|c| c.2 == 0)) }
    /// Whether no value contains another of the same type.
    pub(super) fn is_flat(&self) -> bool { self.ctors.iter().all(|c| c.children.is_empty()) }
    pub(super) fn count(&self) -> usize { self.ctors.len() }
    pub(super) fn nth(&self, i: usize) -> u32 { self.first_ctor + i as u32 }
    /// Which argument of the recursor the branch of a constructor is, where `at`
    /// is that of the value.
    pub(super) fn branch(&self, ctor: u32, at: usize) -> usize { at - self.indices - self.ctors.len() + (ctor - self.first_ctor) as usize }
    pub(super) fn first_ctor(&self) -> u32 { self.first_ctor }
    /// How many fields a constructor has, and which of them are recursive.
    pub(super) fn contents(&self, i: usize) -> (usize, Vec<usize>) {
        let c = &self.ctors[i];
        (c.fields, c.children.iter().map(|c| c.0).collect())
    }
    /// For each recursive field, whether its result needs no arguments.
    pub(super) fn simple_children(&self, ctor: u32) -> Vec<bool> {
        self.ctors[(ctor - self.first_ctor) as usize].children.iter().map(|c| c.2 == 0).collect()
    }

    pub(super) fn constructor(&self) -> Result<u32> {
        ensure(!self.co && self.ctors.len() == 1, "expected record")?;
        Ok(self.first_ctor)
    }
    pub(super) fn constructors(&self) -> std::ops::Range<u32> { self.first_ctor..self.first_ctor + self.ctors.len() as u32 }
}

impl Module {
    /// Which argument of its recursor a value of a family is.
    pub(super) fn scrutinee(&self, id: u32) -> Option<usize> {
        let f = self.families.get(&id)?;
        if f.co || f.eta { return None }
        let first = f.first + f.members;
        let minors = self.families[&f.first].rec - first;
        Some(self.modes.get(&id).map_or(0, Vec::len) + f.members as usize + minors as usize + f.indices)
    }
}

#[derive(Clone)]
pub(super) struct Family {
    pub(super) class: bool,
    pub prop: bool,
    pub(super) parents: Vec<u32>,
    pub(super) owner: String,
    pub(super) params: Vec<String>,
    pub(super) eta: bool,
    pub(super) rec: u32,
    pub(super) indices: usize,
    pub(super) co: bool,
    first: u32,
    pub(super) members: u32,
    first_ctor: u32,
    pub(super) ctors: Vec<Shape>,
    pub(super) projections: Vec<String>,
    /// Operators and the fields they mean.
    pub(super) operators: Vec<(String, usize)>,
    /// For a field written `∀ { x: A }, …`, which of its arguments calls leave out.
    pub(super) hidden: Vec<(usize, Vec<bool>)>,
    /// What the arguments of a field are called, `""` for those without a name.
    pub(super) called: Vec<(usize, Vec<Argument>)>,
}

impl Family {
    /// Whether a constructor of this type takes a value of it, or of one declared with it.
    pub(super) fn recursive(&self) -> bool { self.members > 1 || self.ctors.iter().any(|c| !c.children.is_empty()) }
}

/// The fields that hide arguments, when `parents` come before them.
pub(super) fn hidden_fields(ast: &s::Ast<'_>, fields: &[s::Node<s::Field>], parents: usize) -> Vec<(usize, Vec<bool>)> {
    fields.iter().enumerate().map(|(i, f)| (parents + i, hidden_arguments(ast, f.kind.value))).filter(|h| !h.1.is_empty()).collect()
}

/// What the type of a field calls one of its arguments, and the tactic that
/// finds it for a call that leaves it out.
#[derive(Clone, Debug, Default)]
pub(super) struct Argument { pub name: String, pub tactic: Option<String> }

impl Module {
    /// The fields whose calls can run a tactic, and which.
    pub fn field_tactics(ast: &s::Ast<'_>, fields: &[s::Node<s::Field>]) -> Vec<(s::Name, Vec<String>)> {
        called_fields(ast, fields, 0).into_iter()
            .map(|(i, args)| (fields[i].kind.name, args.into_iter().filter_map(|a| a.tactic).collect::<Vec<_>>()))
            .filter(|f| !f.1.is_empty()).collect()
    }
}

/// The arguments of the fields that name any.
pub(super) fn called_fields(ast: &s::Ast<'_>, fields: &[s::Node<s::Field>], parents: usize) -> Vec<(usize, Vec<Argument>)> {
    fields.iter().enumerate().map(|(i, f)| {
        let found = field_params(ast, f.kind.value).into_iter().map(|p| p.map_or_else(Argument::default, |p| Argument {
            name: ast[p.kind.name.kind].to_owned(),
            tactic: given(ast, p).and_then(|x| defaults::default_tactic(ast, x)).map(str::to_owned),
        }));
        (parents + i, found.collect::<Vec<_>>())
    }).filter(|f| f.1.iter().any(|arg| !arg.name.is_empty())).collect()
}

/// What a parameter has after `:=`.
fn given(ast: &s::Ast<'_>, p: &s::Node<s::Param>) -> Option<Index> {
    let i = ast.defaults.binary_search_by_key(&p.kind.ty.0, |x| x.0.0).ok()?;
    Some(ast.defaults[i].1)
}

/// The arguments that the type of a field takes. Those of `A → B` have no name.
fn field_params<'s>(ast: &'s s::Ast<'_>, mut ty: Index) -> Vec<Option<&'s s::Node<s::Param>>> {
    let mut found = vec![];
    loop {
        match &ast[ty].kind {
            X::Group(x) => ty = *x,
            X::Binary(Binary::Arrow, _, rest) => { found.push(None); ty = *rest }
            X::Call(f, args) if matches!(&ast[*f].kind, X::Path(p) if p.len() == 1 && ast[p[0].kind] == "Pi")
                && let [arg] = args.as_slice() && let X::Lambda(ps, body) = &ast[arg.kind.value].kind =>
            {
                found.extend(ps.iter().map(Some));
                ty = *body
            }
            _ => return found,
        }
    }
}

// Which arguments a field's type puts in braces, up to the last one.
fn hidden_arguments(ast: &s::Ast<'_>, mut ty: Index) -> Vec<bool> {
    let (mut found, mut end) = (vec![], 0);
    loop {
        match &ast[ty].kind {
            X::Group(x) => ty = *x,
            X::Binary(Binary::Arrow, _, rest) => { found.push(false); ty = *rest }
            X::Call(f, args) if matches!(&ast[*f].kind, X::Path(p) if p.len() == 1 && ast[p[0].kind] == "Pi")
                && let [arg] = args.as_slice() && let X::Lambda(ps, body) = &ast[arg.kind.value].kind =>
            {
                for p in ps {
                    found.push(p.kind.braced && p.kind.mode == Mode::Implicit);
                    if found.last() == Some(&true) { end = found.len() }
                }
                ty = *body
            }
            _ => break,
        }
    }
    found.truncate(end);
    found
}
// Keep patterns flat. A column is an absolute context position, so
// introducing another minor never requires lifting the other columns.
#[derive(Clone, Copy)]
enum Test {
    Path(s::PatId),
    /// `⟨a, b, …⟩`, from the pattern at this position on.
    Tuple(s::PatId, usize),
    Nat(u64),
    /// Any constructor, with an arm of its own for each: `match (a, b) { _ => e }`.
    Each,
}

/// The constructor of a branch.
#[derive(Clone, Copy)]
struct Case<'a> {
    name: &'a str,
    /// The names of its fields.
    labels: &'a [String],
    fields: usize,
    /// How many results of the recursion come with them.
    ih: usize,
    /// `(family_id, ctor_id)` when splitting a nominal family.
    origin: Option<(u32, u32)>,
}

#[derive(Clone)]
struct Row {
    arm: usize,
    test: Option<Test>,
    columns: Vec<(usize, Test)>,
    bindings: Vec<(usize, s::Name)>,
}

struct Matrix<'a> {
    arms: &'a [s::Node<s::Arm>],
    used: Vec<bool>,
    inferred: Option<E>,
    recursive: bool,
    // The flag tells whether it is a fact, which may have no name.
    general: Vec<(Option<SymId>, bool, usize)>,
    varied: u64,
    nat_motive: Option<E>,
    // Context positions, in order, whose bindings the next split generalizes.
    rebind: Vec<usize>,
    // Where the splits of this match begin.
    first: usize,
    // Where the values are, if it is on several.
    values: Vec<usize>,
    // A name for the equation of each case, and where the value is.
    equation: Option<(s::Name, usize)>,
    // Whether the goal has a call written out that goes on with the value.
    written: bool,
    // Whether the goal mentions the value being matched.
    dependent: bool,
    // Whether the next split also collects the results at everything below.
    below: bool,
    // The constructors around the place that is checked now.
    case: Vec<String>,
    // How many cases a final `_` stood for, and those that it doesn't prove.
    others: usize,
    failed: Vec<(String, Box<Error>)>,
    // The values of the arms, as functions of what is generalized.
    leaves: Vec<E>,
    // The same from an earlier time, to put them together again.
    known: Option<std::vec::IntoIter<E>>,
}

/// Something in scope that a match abstracts over.
#[derive(Clone, Copy)]
struct General {
    // From the end of the context.
    index: usize,
    name: Option<SymId>,
    ty: E,
    // Only here since its type mentions the value.
    follows: bool,
}

impl Matrix<'_> {
    /// Every case in which the final `_` failed, as one error.
    fn all_proved(&mut self) -> Result<()> {
        Error::each("`_`", std::mem::take(&mut self.failed), self.others, "cases").map_or(Ok(()), Err)
    }
}

// The rows of a match, by the constructor that they test for.
struct Rows<'a> {
    rows: Vec<Row>,
    named: Vec<(&'a str, u32)>,
    /// These apply to every constructor.
    any: Vec<u32>,
}

impl<'a> Rows<'a> {
    fn new(ast: &s::Ast<'a>, rows: Vec<Row>) -> Self {
        let (mut named, mut any) = (vec![], vec![]);
        for (i, row) in rows.iter().enumerate() {
            let name = match row.test {
                Some(Test::Nat(n)) => if n == 0 { "Zero" } else { "Succ" },
                Some(Test::Path(pat)) if let Pattern::Path(path, _) = &ast[pat].kind => ast[path.last().unwrap().kind],
                _ => { any.push(i as u32); continue }
            };
            named.push((name, i as u32));
        }
        named.sort_unstable();
        Self { rows, named, any }
    }

    /// The rows for a constructor, in order.
    fn of(&self, name: &str) -> impl Iterator<Item = &Row> {
        let from = self.named.partition_point(|r| r.0 < name);
        let mut found: Vec<_> = self.named[from..].iter().take_while(|r| r.0 == name).map(|r| r.1).chain(self.any.iter().copied()).collect();
        found.sort_unstable();
        found.into_iter().map(|i| &self.rows[i as usize])
    }
}

/// One constructor of a match, around an arm. Later splits can take its fields
/// apart. Nothing here is updated for that. See [Elab::standing].
pub(super) struct Split {
    refined: Option<Refined>,
    /// How many entries the context had with the fields.
    depth: usize,
    /// The positions whose bindings are generalized. Copies of them follow.
    moved: Vec<usize>,
}

/// A context position that was split, with the constructor that stands there in
/// this branch. Values that depend on the position have the constructor in their
/// types, so its name has to mean it too.
#[derive(Clone, Copy)]
struct Refined {
    pos: usize,
    value: E,
    // The constructor's own type, where its indices can differ from the ones
    // that the position was declared with.
    ty: Option<E>,
}

/// What a name means now, after all splits.
#[derive(Clone, Copy)]
pub(super) struct Standing {
    pub pos: usize,
    pub value: E,
    pub ty: E,
}

#[derive(Clone, Copy)]
enum KnownIndex {
    Zero,
    Succ(E),
    // Constructor `k`, without fields, of a plain enumeration.
    Case { family: u32, ls: u32, k: usize },
}

impl KnownIndex {
    // Different constructors can't be the same index.
    fn clashes(self, other: KnownIndex) -> bool {
        match (self, other) {
            (KnownIndex::Zero, KnownIndex::Succ(_)) | (KnownIndex::Succ(_), KnownIndex::Zero) => true,
            (KnownIndex::Case { family: f, k, .. }, KnownIndex::Case { family: g, k: l, .. }) => f == g && k != l,
            _ => false,
        }
    }
}

#[derive(Clone)]
pub(super) struct Shape {
    pub(super) name: String,
    // Published as `Type::name` alone.
    pub(super) shared: bool,
    pub(super) fields: usize,
    pub(super) labels: Vec<String>,
    // Field position and destination member for each IH.
    pub(super) children: Vec<(usize, u16, usize)>,
}

/// One type of a block, with what its checked declaration doesn't say.
pub(super) struct Member {
    pub name: String,
    pub class: bool,
    pub prop: bool,
    /// The names of the parameters, and which of them are dictionaries.
    pub labels: Vec<String>,
    pub modes: Vec<Mode>,
    pub parents: Vec<Vec<instance::Head>>,
    /// Each with its full name.
    pub ctors: Vec<(String, Shape)>,
    pub projections: Vec<String>,
    pub defaults: Vec<defaults::DefaultArg>,
    pub field_defaults: Vec<defaults::DefaultArg>,
    /// See [Family].
    pub operators: Vec<(String, usize)>,
    pub hidden: Vec<(usize, Vec<bool>)>,
    pub called: Vec<(usize, Vec<Argument>)>,
}

pub(super) fn is_class(ast: &s::Ast<'_>, h: &s::Header) -> bool {
    ast.syntax.iter().any(|note| matches!(note, s::Surface::Class(id, _)
        if matches!(&ast[*id].kind.item, Item::Struct(c, ..) if c.name == h.name)))
}

pub(super) fn is_prop(ast: &s::Ast<'_>, h: &s::Header) -> bool {
    ast.syntax.iter().any(|note| matches!(note, s::Surface::Prop(id)
        if matches!(&ast[*id].kind.item, Item::Inductive(c, ..) | Item::Struct(c, ..) if c.name == h.name)))
}

struct Header<'a> {
    item: &'a Item,
    h: &'a s::Header,
    indices: Vec<(Option<s::Name>, Index)>,
    sort: Option<Index>,
}

/// Untagged parents use their family name as the evidence field.
pub fn parents(ast: &s::Ast<'_>, header: &s::Header) -> Vec<(SymId, Index)> {
    ast.syntax.iter().find_map(|s| {
        let (s::Surface::Class(id, parents) | s::Surface::Extends(id, parents)) = s else { return None };
        let Item::Struct(h, ..) = &ast[*id].kind.item else { return None };
        if h.name != header.name { return None }
        Some(parents.iter().map(|&(ty, tag)| {
            let head = match ast[ty].kind {
                X::Generic(f, ..) | X::Call(f, _) => f,
                _ => ty,
            };
            let field = tag.map_or_else(|| match &ast[head].kind {
                X::Path(path) => path.last().unwrap().kind,
                _ => header.name.kind,
            }, |n| n.kind);
            (field, ty)
        }).collect())
    }).unwrap_or_default()
}

struct Lowered {
    parents: Vec<Vec<instance::Head>>,
    univ_params: u16,
    defaults: Vec<defaults::DefaultArg>,
    field_defaults: Vec<defaults::DefaultArg>,
    /// The fields that take something as `&mut`, by position.
    lends: Vec<(usize, Lends)>,
    params: Vec<k1_arena::ExprId>,
    decl: IndDecl,
    shapes: Vec<Shape>,
    projections: Vec<String>,
    rec_refs: Vec<(s::Span, u16)>,
}

impl Module {
    pub(super) fn block(
        &mut self,
        ast: &s::Ast<'_>,
        item: &Item,
        a: &mut Arena,
        ctx: &mut Vec<(Option<SymId>, E)>,
        accept: &mut dyn FnMut(Checked),
    ) -> Result<Checked> {
        let items = match item {
            Item::Mutual(ids) => {
                ensure(!ids.is_empty() && ids.len() <= u16::MAX as usize, "block size")?;
                let mut items = vec![];
                for &id in ids {
                    let decl = &ast[id].kind;
                    ensure(!decl.instance && matches!(decl.item, Item::Inductive(..)),
                           "expected mutual inductive")?;
                    items.push(&decl.item);
                }
                items
            }
            _ => vec![item],
        };
        let mut headers = vec![];
        let mut targets = HashMap::default();
        let mut seen = heather_k1::hash::HashSet::default();
        for item in items {
            let (h, sort) = match item {
                Item::Inductive(h, t, _) | Item::Struct(h, t, _) | Item::Coinductive(h, t, _) => (h, t),
                _ => unreachable!(),
            };
            let mut level = None;
            let mut index_syntax = vec![];
            let mut tail = *sort;
            while let Some(i) = tail {
                match ast[i].kind {
                    X::Sort(l) => { level = l; break },
                    X::Binary(Binary::Arrow, a, b) if !matches!(item, Item::Struct(..)) => {
                        index_syntax.push((None, a));
                        tail = Some(b)
                    }
                    X::Call(f, ref args) if !matches!(item, Item::Struct(..)) && args.len() == 1
                        && matches!(&ast[f].kind, X::Path(path) if path.len() == 1 && ast[path[0].kind] == "Pi")
                        && let X::Lambda(ps, body) = &ast[args[0].kind.value].kind => {
                        ensure(ps.iter().all(|p| p.kind.mode == Mode::Explicit), "expected explicit indices")?;
                        index_syntax.extend(ps.iter().map(|p| (Some(p.kind.name), p.kind.ty)));
                        tail = Some(*body)
                    }
                    _ => return Err("expected small family".into()),
                }
            }
            let name = ast[h.name.kind];
            ensure(seen.insert(name.to_owned()), "duplicate family")?;
            targets.insert(name, (headers.len() as u16, index_syntax.len()));
            headers.push(Header { item, h, indices: index_syntax, sort: level });
        }
        let first = headers[0].h;
        a.levels.bind(ast, &[first])?;
        let mut block = IndBlock { eta: matches!(item, Item::Struct(..)), univ_params: first.universes.len() as u16, params: vec![], members: vec![] };
        let mut metadata = vec![];
        let mut field_lends = vec![];
        let mut signs = vec![];
        let mut all_rec_refs = vec![];
        let co = matches!(item, Item::Coinductive(..));
        for header in headers {
            let h = header.h;
            ensure(h.universes.iter().map(|n| n.kind).eq(first.universes.iter().map(|n| n.kind)),
                   "different mutual universes")?;
            ctx.clear();
            let name = self.qualified(ast[h.name.kind]).into_owned();
            let class = is_class(ast, h);
            let prop = is_prop(ast, h);
            signs.extend(Self::type_sign(ast, h)?.map(|sign| (sign, metadata.len() as u32)));
            let labels = h.params.iter().map(|p| ast[p.kind.name.kind].to_owned()).collect();
            let modes = h.params.iter().map(|p| if p.kind.mode == Mode::Inst { Mode::Inst } else { Mode::Explicit }).collect();
            let Lowered { parents, univ_params, defaults, field_defaults, params, mut decl, shapes, projections, lends, rec_refs } =
                self.lower_member(ast, header, &targets, a, ctx)?;
            all_rec_refs.extend(rec_refs);
            let mut own = heather_k1::hash::HashSet::default();
            for shape in &shapes {
                ensure(co || own.insert(shape.name.as_str()), "duplicate constructor")?;
            }
            self.fresh(&name).map_err(|e| e.at(h.name.span))?;
            if !co { shapes.iter().try_for_each(|c| self.fresh(&self.published(&name, c)))?; }
            if co {
                let block = Box::new(CoIndDecl {
                    univ_params, params, indices: decl.indices, sort: decl.sort,
                    fields: decl.ctors.pop().unwrap().fields,
                });
                let checked = Checked::Coind(block);
                let Checked::Coind(block) = &checked else { unreachable!() };
                self.settled()?;
                let _checking = trace::phase_of(trace::KERNEL, "declarations");
                let range = if self.tactics.as_ref().is_some_and(|s| !s.pending.is_empty()) {
                    self.publish(univ_params, &[], &checked, GAS, accept)
                } else { self.db.get_mut().add_coind(block, GAS) }.map_err(|e| Error::kernel(e, "K1 rejected coinductive"))?;
                let first = range.start;
                self.register_coind(range, block, Member { name, class, prop: false, labels, modes, parents, ctors: vec![], projections, defaults, field_defaults, operators: vec![], hidden: vec![], called: vec![] });
                if self.record_info {
                    for (span, member) in all_rec_refs {
                        self.push_global_info(span, first + u32::from(member));
                    }
                }
                return Ok(checked);
            }
            if block.members.is_empty() {
                block.univ_params = univ_params;
                block.params = params;
            } else {
                ensure(block.params.len() == params.len()
                    && block.params.iter().zip(params).all(|(&x, y)| self.db.get_mut().equal(x, y)),
                    "different mutual parameters")?;
            }
            let operators = self.written_operators(ast, item, class, &projections, &decl)?;
            block.members.push(decl);
            field_lends.extend(lends);
            let ctors = shapes.into_iter().map(|shape| (self.published(&name, &shape), shape)).collect();
            let hidden = if let Item::Struct(_, _, fs) = item { hidden_fields(ast, fs, projections.len() - fs.len()) } else { vec![] };
            let called = if let Item::Struct(_, _, fs) = item { called_fields(ast, fs, projections.len() - fs.len()) } else { vec![] };
            metadata.push(Member { name, class, prop, labels, modes, parents, ctors, projections, defaults, field_defaults, operators, hidden, called });
        }
        let checked = Checked::Block(block);
        let Checked::Block(block) = &checked else { unreachable!() };
        self.settled()?;
        let _checking = trace::phase_of(trace::KERNEL, "declarations");
        let range = if self.tactics.as_ref().is_some_and(|s| !s.pending.is_empty()) {
            self.publish(block.univ_params, &[], &checked, GAS, accept)
        } else { self.db.get_mut().add_ind(block, GAS) }.map_err(|e| Error::kernel(e, "K1 rejected block"))?;
        for member in &metadata { self.declare_operators(member); }
        let first = range.start;
        self.register_block(range, block, metadata, field_lends, Self::add_instance);
        if self.record_info {
            for (span, member) in all_rec_refs {
                self.push_global_info(span, first + u32::from(member));
            }
        }
        for (sign, i) in signs { self.declare_sign(sign, first + i); }
        Ok(checked)
    }

    /// Enter the names of a coinductive type that was published at `range`.
    pub(super) fn register_coind(&mut self, range: std::ops::Range<u32>, block: &CoIndDecl, member: Member) {
        let Member { name, labels, modes, projections, defaults, .. } = member;
        self.record_params(range.start..range.end - 1, block.univ_params);
        self.recursors.insert(range.end - 1, range.start);
        self.count = range.end as usize;
        self.register(&name, range.start, modes.into_iter().map(Parameter::unnamed).collect());
        if !defaults.is_empty() { self.defaults.insert(range.start, defaults); }
        for (i, field) in block.fields.iter().enumerate() {
            let recursive = matches!(field, FieldDecl::Rec { .. });
            self.observations.insert(range.start + 1 + i as u32, (range.start, recursive));
        }
        self.families.insert(range.start, Family {
            class: false, prop: false, parents: vec![], eta: false, owner: name, params: labels, rec: range.end - 1, ctors: vec![], projections, operators: vec![], hidden: vec![], called: vec![], indices: block.indices.len(),
            co: true, first: range.start, members: 1, first_ctor: range.start + 1,
        });
    }

    /// Enter the names of a block that was published at `range`. A parent of a
    /// class is an instance, which goes to `instance`.
    pub(super) fn register_block(&mut self, range: std::ops::Range<u32>, block: &IndBlock, members: Vec<Member>, lends: Vec<(usize, Lends)>,
        instance: impl Fn(&mut Self, Vec<instance::Head>, u32, Vec<Mode>))
    {
        self.count = range.end as usize;
        // Only recursors have an extra universe. Primitive projections
        // have the same universe parameters as the record.
        let size = block.members.len() as u32;
        let end = if block.eta { range.end } else { range.end - size };
        self.record_params(range.start..end, block.univ_params);
        // Only a record has them, and it stands alone.
        for (i, lends) in lends { self.lends.insert(range.start + 2 + i as u32, lends); }
        let mut ctor = range.start + size;
        for (i, member) in members.into_iter().enumerate() {
            let Member { name, class, prop, labels, modes, parents, ctors, projections, defaults, field_defaults, operators, hidden, called } = member;
            let id = range.start + i as u32;
            let rec = if block.eta { id } else { end + i as u32 };
            let mut ctor_modes = vec![Parameter::unnamed(Mode::Implicit); block.params.len()];
            for (slot, &mode) in ctor_modes.iter_mut().zip(&modes) {
                if mode == Mode::Inst { slot.mode = Mode::Inst; }
            }
            self.register(&name, id, modes.into_iter().map(Parameter::unnamed).collect());
            if !defaults.is_empty() { self.defaults.insert(id, defaults); }
            if !field_defaults.is_empty() { self.defaults.insert(ctor, field_defaults); }
            let first_ctor = ctor;
            if !ctors.is_empty() {
                let at = self.constructors.partition_point(|c| c.0 < ctor);
                self.constructors.insert(at, (ctor, id));
            }
            for (name, _) in &ctors {
                let mut modes = ctor_modes.clone();
                if class { modes.extend(parents.iter().map(|_| Parameter::unnamed(Mode::Inst))); }
                self.register(name, ctor, modes);
                ctor += 1;
            }
            // A class's parent projection is itself an instance with one child goal.
            // A record's parents are ordinary fields, reached by projection only.
            self.has_parents |= !parents.is_empty();
            let mut superclasses = Vec::with_capacity(parents.len());
            for (pos, key) in parents.into_iter().enumerate() {
                let instance::Head::Global(parent) = key[0] else { unreachable!() };
                superclasses.push(parent);
                if !class { continue }
                let mut modes = vec![Mode::Implicit; block.params.len()];
                modes.push(Mode::Inst);
                instance(self, key, id + 2 + pos as u32, modes);
            }
            if block.eta {
                for proj in id + 2..range.end {
                    self.observations.insert(proj, (id, false));
                }
            } else {
                self.recursors.insert(rec, id);
            }
            let operates = !operators.is_empty();
            self.families.insert(id, Family {
                class, prop, parents: superclasses, eta: block.eta, owner: name, params: labels, rec, projections, indices: block.members[i].indices.len(),
                ctors: ctors.into_iter().map(|c| c.1).collect(),
                operators, hidden, called, co: false, first: range.start, members: size, first_ctor,
            });
            if operates { self.operator_classes.push(id); }
        }
    }

    // The name of a constructor, given the full name of its type.
    fn published(&self, family: &str, shape: &Shape) -> String {
        if shape.shared { format!("{family}::{}", shape.name) } else { self.qualified(&shape.name).into_owned() }
    }

    fn lower_member(
        &mut self,
        ast: &s::Ast<'_>,
        Header { item, h, indices: index_syntax, sort }: Header<'_>,
        targets: &HashMap<&str, (u16, usize)>,
        a: &mut Arena,
        ctx: &mut Vec<(Option<SymId>, E)>,
    ) -> Result<Lowered> {
        let name = ast[h.name.kind];
        let co = matches!(item, Item::Coinductive(..));
        let mut projections = vec![];
        let mut specs = vec![];
        let mut parent_count = 0;
        let mut parent_keys = vec![];
        match item {
            Item::Inductive(_, _, cs) => {
                for c in cs {
                    ensure(
                        c.kind.params.iter().all(|p| p.kind.mode == Mode::Explicit),
                        "unsupported constructor",
                    )?;
                    specs.push((
                        (ast[c.kind.name.kind].to_owned(), ast.shares_name(c.kind.name)),
                        c.kind.result,
                        c.kind
                            .params
                            .iter()
                            .map(|p| (p.kind.name.kind, Some(p.kind.name.span), p.kind.ty))
                            .collect::<Vec<_>>(),
                    ));
                }
            }
            Item::Struct(_, _, fs) | Item::Coinductive(_, _, fs) => {
                let mut fields: Vec<(SymId, Option<s::Span>, Index)> =
                    parents(ast, h).into_iter().map(|(sym, ty)| (sym, None, ty)).collect();
                parent_count = fields.len();
                fields.extend(fs.iter().map(|f| (f.kind.name.kind, Some(f.kind.name.span), f.kind.value)));
                projections = fields.iter().map(|(sym, _, _)| ast[*sym].to_owned()).collect();
                specs.push((("mk".to_owned(), true), None, fields));
            }
            _ => unreachable!(),
        }
        let mut children = vec![];
        let mut el = Elab::new(ast, self, a, ctx, &mut children);
        let (defaults, values, lends, sort, indices, shapes, ctors, rec_refs) = el.run_and_harvest(|el| {
            let defaults = el.header(h, false)?;
            if let Item::Struct(_, _, fs) = item {
                for p in fs.iter().flat_map(|f| field_params(ast, f.kind.value)).flatten() {
                    if let Some(value) = given(ast, p) { el.runs_at_calls(value)?; }
                }
            }
            let mut values = vec![];
            let mut lends = vec![];
            // A family without a level of its own is as large as its generic parameters.
            let own = sort.is_none();
            let mut sort = sort.map(|i| el.level(i, 0)).transpose()?.unwrap_or(0);
            if own {
                for (p, &(_, t)) in h.params.iter().zip(el.ctx.iter()) {
                    if p.kind.generic && let Sort(l) = el.a.get(t) {
                        sort = el.a.levels.max(sort, l)?;
                    }
                }
            }
            let p = el.ctx.len();
            ensure(p + index_syntax.len() < 64, "too many indices")?;
            let mut indices = vec![];
            for (name, i) in index_syntax {
                let t = el.ty(i, 0)?.0;
                indices.push(t);
                el.ctx.push((name.map(|n| n.kind), t));
                if el.module.record_info && let Some(n) = name {
                    el.bind_ctx_span(el.ctx.len() - 1, n.kind, n.span);
                }
            }
            let count = indices.len();
            if !co {
                el.ctx.truncate(p)
            }
            let mut shapes = vec![];
            let mut ctors = vec![];
            let mut rec_refs = vec![];
            for ((ctor, shared), result, fields) in specs {
                let mut field_names = heather_k1::hash::HashSet::default();
                let mut domains = vec![];
                let mut children = vec![];
                let labels = fields.iter().map(|(sym, _, _)| ast[*sym].to_owned()).collect();
                for (sym, field_span, i) in fields {
                    ensure(
                        el.ctx.len() < 64 && field_names.insert(sym),
                        "duplicate or excessive fields",
                    )?;
                    if domains.len() < parent_count {
                        let (t, level) = el.ty(i, 0)?;
                        let key = el.a.key(el.module, t).map_err(|_| "a parent must be a record or a class")?;
                        ensure(matches!(key[0], instance::Head::Global(id) if el.module.families.get(&id).is_some_and(|f| f.eta)),
                            "a parent must be a record or a class")?;
                        parent_keys.push(key);
                        sort = el.a.levels.max(sort, level)?;
                        el.ctx.push((Some(sym), t));
                        // Later parents and fields find what this one gives.
                        if is_class(ast, h) {
                            el.locals.push(el.ctx.len() - 1);
                            el.one_of_each(p).map_err(|e| e.at(ast[i].span))?;
                        }
                        domains.push(Field::Plain(t));
                        continue;
                    }
                    // Recognize a positive recursive occurrence at the end
                    // of a function telescope before elaborating its codomain.
                    let mut end = i;
                    let mut binders = vec![];
                    loop {
                        if co { break }
                        el.a.tick(binders.len())?;
                        match &el.ast[end].kind {
                            X::Group(x) => end = *x,
                            X::Binary(Binary::Arrow, dom, cod) => {
                                binders.push((Some(*dom), &[][..]));
                                end = *cod;
                            }
                            X::Call(f, args) if el.name(*f) == Some("Pi") && args.len() == 1
                                && let X::Lambda(ps, body) = &el.ast[args[0].kind.value].kind => {
                                binders.push((None, ps.as_slice()));
                                end = *body;
                            }
                            _ => break,
                        }
                    }
                    let head = el.applied(end).0;
                    if let Some(&(member, arity)) = el.family_head(head).and_then(|n| targets.get(n))
                        && !binders.iter().flat_map(|(_, ps)| *ps)
                            .any(|p| Some(el.ast[p.kind.name.kind]) == el.name(head))
                    {
                        if el.module.record_info {
                            rec_refs.push((el.ast[head].span, member));
                        }
                        let start = el.ctx.len();
                        for (dom, ps) in binders {
                            if let Some(dom) = dom {
                                let t = el.ty(dom, 0)?.0;
                                el.ctx.push((None, t));
                            } else {
                                el.params(ps, 0)?;
                            }
                        }
                        // Another member of the block has indices of its own.
                        let known = (el.name(head) == Some(name)).then_some((p, &indices[..]));
                        let xs = el.family_indices(end, h, arity, known)?;
                        let tele = el.ctx.drain(start..).map(|(_, t)| t).collect::<Vec<_>>();
                        el.locals.retain(|&i| i < start);
                        ensure(co || projections.is_empty(), "recursive struct")?;
                        children.push((domains.len(), member, tele.len()));
                        if !co {
                            // K1 rejects any later dependence on recursive fields.
                            let placeholder = el.a.put(Nat)?;
                            el.ctx.push((Some(sym), placeholder));
                            if el.module.record_info && let Some(sp) = field_span {
                                if matches!(item, Item::Inductive(..)) {
                                    el.bind_ctx_span(el.ctx.len() - 1, sym, sp);
                                } else {
                                    el.bind_ctx_span_silent(el.ctx.len() - 1, sym, sp);
                                }
                            }
                        }
                        domains.push(Field::Recursive(member, tele, xs));
                    } else {
                        let (t, level) = if matches!(item, Item::Struct(..)) {
                            let (t, level, lent) = el.field_type(i)?;
                            lends.extend(lent.map(|l| (domains.len(), l)));
                            (t, level)
                        } else { el.ty(i, 0)? };
                        // A family-valued field can live above every parameter.
                        if matches!(item, Item::Struct(_, None, _)) {
                            sort = el.a.levels.max(sort, level)?;
                        }
                        if matches!(item, Item::Struct(..))
                            && let Ok(j) = ast.defaults.binary_search_by_key(&i.0, |x| x.0.0)
                        {
                            let value = el.check(ast.defaults[j].1, t, 1)?;
                            values.push((el.ctx.len(), el.close_default(t, value)?));
                        }
                        if !co {
                            el.ctx.push((Some(sym), t));
                            if el.module.record_info && let Some(sp) = field_span {
                                if matches!(item, Item::Inductive(..)) {
                                    el.bind_ctx_span(el.ctx.len() - 1, sym, sp);
                                } else {
                                    el.bind_ctx_span_silent(el.ctx.len() - 1, sym, sp);
                                }
                            }
                            if let Item::Struct(_, _, fs) = item && let Some(f) = fs.get(domains.len() - parent_count) { el.declare_symbol(f.kind.name) }
                        }
                        domains.push(Field::Plain(t));
                    }
                }
                let result = match result {
                    Some(i) => {
                        let res_head = el.applied(i).0;
                        ensure(el.family_head(res_head) == Some(name), "wrong constructor result")?;
                        if el.module.record_info && let Some(&(member, _)) = targets.get(name) {
                            rec_refs.push((el.ast[res_head].span, member));
                        }
                        el.family_indices(i, h, count, Some((p, &indices)))?
                    }
                    None if count == 0 || co => vec![],
                    None => return Err("missing result indices".into()),
                };
                shapes.push(Shape { labels, name: ctor, shared, fields: domains.len(), children });
                ctors.push((domains, result));
                el.ctx.truncate(p);
                el.locals.retain(|&i| i < p);
            }
            el.resolve()?;
            el.all_filled()?;
            Ok((defaults, values, lends, sort, indices, shapes, ctors, rec_refs))
        })?;
        let univ_params = a.levels.generalize()?;
        a.finish()?;
        let mut memo = vec![];
        let defaults = self.export_defaults(ast, h, a, defaults, &mut memo, univ_params)?;
        let mut export = |x| {
            let x = a.zonk(x)?;
            a.export(self, x, &mut memo, 0)
        };
        let mut field_defaults = vec![];
        if !values.is_empty() {
            field_defaults.extend(h.params.iter().map(|p| ast[p.kind.name.kind])
                .chain(projections.iter().map(String::as_str))
                .map(defaults::DefaultArg::none));
            for (i, term) in values {
                field_defaults[i].value = Some(export(term)?);
            }
        }
        let params = ctx.iter().map(|&(_, t)| export(t)).collect::<Result<_>>()?;
        let indices = indices
            .into_iter()
            .map(&mut export)
            .collect::<Result<Vec<_>>>()?;
        let mut out = vec![];
        for (fields, result) in ctors {
            let mut fs = vec![];
            for t in fields {
                fs.push(match t {
                    Field::Plain(t) => FieldDecl::Plain(export(t)?),
                    Field::Recursive(member, tele, xs) => FieldDecl::Rec {
                        member,
                        tele: tele.into_iter().map(&mut export).collect::<Result<_>>()?,
                        indices: xs.into_iter().map(&mut export).collect::<Result<_>>()?,
                    },
                });
            }
            out.push(CtorDecl {
                fields: fs,
                result_indices: result.into_iter().map(&mut export).collect::<Result<_>>()?,
            });
        }
        for value in field_defaults.iter().filter_map(|p| p.value) {
            ensure(self.db.get_mut().def_eq(univ_params, value, value, GAS)
                .map_err(|e| Error::kernel(e, "K1 rejected field default"))?, "invalid field default")?;
        }
        Ok(Lowered {
            field_defaults,
            parents: parent_keys,
            univ_params, defaults, params, shapes, projections, lends,
            decl: IndDecl { indices, sort: a.levels.closed(sort)?, ctors: out },
            rec_refs,
        })
    }
}

/// The type of a call as its arguments arrive. A part of it gets all of them at
/// once when it is read. Putting each one into everything that follows would
/// cost the square of their number.
pub(super) struct Telescope {
    rest: E,
    given: Vec<E>,
}
impl Telescope {
    pub(super) fn new(ty: E) -> Self { Self { rest: ty, given: vec![] } }
    /// What [Arena::next_argument] gave, for [Elab::argument].
    pub(super) fn after(&self, rest: E) -> Rest<'_> { Rest { rest, given: &self.given } }
}
/// What follows an argument in a function's type, under its binder. The
/// arguments before it are still to be put in.
#[derive(Clone, Copy)]
pub(super) struct Rest<'a> {
    pub(super) rest: E,
    pub(super) given: &'a [E],
}
impl From<E> for Rest<'_> {
    fn from(rest: E) -> Self { Self { rest, given: &[] } }
}

impl Arena {
    // Direct calls use an IH closed over the outer environment. Specialize
    // the parent in both Nat minors, leaving the final fold arguments alone.
    // An arm that names the value being taken apart means the constructor it
    // matched. The recursive results reuse the arms at smaller values, so the
    // outer value itself must not stay in them.
    fn close_arms(&mut self, module: &Module, fold: E, parent: u32) -> Result<E> {
        let captured = "recursive fold captures parent parameter";
        let (head, mut args) = self.head_args(fold);
        let Rec(rec, _) = head else { return Err(captured.into()) };
        let family = module.recursors.get(&rec).and_then(|id| module.families.get(id)).ok_or(captured)?;
        ensure(family.indices == 0 && !family.co, captured)?;
        // After the parameters come the motives and the arms of all types that
        // are defined together.
        let (mut before, mut all) = (0, 0);
        for id in family.block() {
            let other = &module.families[&id];
            if other.first_ctor < family.first_ctor { before += other.ctors.len(); }
            all += other.ctors.len();
        }
        let members = family.members as usize;
        let count = args.len().checked_sub(all + members).ok_or(captured)?;
        let own = count + module.recursors[&rec].checked_sub(family.first).ok_or(captured)? as usize;
        let Lam(ty, _) = self.get(args[own]) else { return Err(captured.into()) };
        let (Global(_, ls), params) = self.head_args(ty) else { return Err(captured.into()) };
        for (k, shape) in family.ctors.iter().enumerate() {
            let slot = count + members + before + k;
            if !self.depends_on(args[slot], parent, 0)? { continue }
            let width = shape.fields + shape.children.len();
            let (mut body, mut domains) = (args[slot], vec![]);
            for _ in 0..width {
                let Lam(dom, inner) = self.get(body) else { return Err(captured.into()) };
                domains.push((None, dom));
                body = inner;
            }
            let ctor = self.put(Global(family.first_ctor + k as u32, ls))?;
            let ctor = self.apply(ctor, &params)?;
            let mut value = self.shift(ctor, width as u32)?;
            for i in (shape.children.len()..width).rev() {
                let field = self.put(Var(i as u32))?;
                value = self.put(App(value, field))?;
            }
            let outer = self.put(Var(parent + width as u32))?;
            let body = self.abstract_vars(body, &[outer])?;
            let body = self.sub(body, value)?;
            args[slot] = self.bind(&domains, body)?;
        }
        let head = self.put(head)?;
        let fold = self.apply(head, &args)?;
        ensure(!self.depends_on(fold, parent, 0)?, captured)?;
        Ok(fold)
    }

    pub(super) fn close_recursive_fold(&mut self, module: &Module, original: E, parent: u32) -> Result<E> {
        let mut term = original;
        let mut args = vec![];
        while let App(f, x) = self.get(term) {
            if self.get(x) == Var(parent) {
                // Nominal recursor applied to its structural argument.
                if !self.depends_on(f, parent, 0)? { return Ok(original) }
                let fold = self.close_arms(module, f, parent)?;
                args.push(x);
                args.reverse();
                return self.apply(fold, &args);
            }
            ensure(matches!(self.get(x), Var(_)), "expected recursive fold")?;
            args.push(x);
            term = f;
        }
        // The results at all parts, of which only the first is wanted here.
        if let Fst(both) = self.get(term) {
            let both = self.close_recursive_fold(module, both, parent)?;
            let term = self.put(Fst(both))?;
            args.reverse();
            return self.apply(term, &args);
        }
        let ElimNat(motive, mut base, mut step, x) = self.get(term) else {
            return Err("expected recursive fold".into());
        };
        ensure(self.get(x) == Var(parent), "expected recursive parameter")?;
        if self.depends_on(base, parent, 0)? {
            let body = self.abstract_vars(base, &[x])?;
            let zero = self.put(Zero)?;
            base = self.sub(body, zero)?;
        }
        if self.depends_on(step, parent, 0)? {
            let Lam(dom, inner) = self.get(step) else { return Err("expected Nat step".into()) };
            let Lam(ih, body) = self.get(inner) else { return Err("expected Nat IH".into()) };
            let outer = self.put(Var(parent + 2))?;
            let body = self.abstract_vars(body, &[outer])?;
            let pred = self.put(Var(1))?;
            let succ = self.put(Succ(pred))?;
            let body = self.sub(body, succ)?;
            let inner = self.put(Lam(ih, body))?;
            step = self.put(Lam(dom, inner))?;
        }
        ensure(!self.depends_on(motive, parent, 0)? && !self.depends_on(step, parent, 0)?,
            "recursive fold captures parent parameter")?;
        let fold = self.put(ElimNat(motive, base, step, x))?;
        args.reverse();
        self.apply(fold, &args)
    }

    pub(super) fn head_args(&self, e: E) -> (solve::Node, Vec<E>) {
        let (mut head, mut n) = (e, 0);
        while let App(f, _) = self.get(head) { (head, n) = (f, n + 1) }
        let mut args = vec![head; n];
        let mut e = e;
        for at in args.iter_mut().rev() {
            let App(f, x) = self.get(e) else { unreachable!() };
            (*at, e) = (x, f);
        }
        (self.get(head), args)
    }
    /// How many arguments a lambda binds.
    pub(super) fn head_arity(&self, mut f: E) -> usize {
        let mut n = 0;
        while let Lam(_, body) = self.get(f) { (f, n) = (body, n + 1) }
        n
    }
    /// The first part of [Self::head_args].
    pub(super) fn head_of(&self, mut e: E) -> solve::Node {
        while let App(f, _) = self.get(e) { e = f }
        self.get(e)
    }
    /// The rest of a function type after an argument. If that is a record given
    /// by its fields, `r.x` in the rest becomes what `x` was given. Otherwise a
    /// literal over several classes names each parent in full in every law of
    /// the next one, and a term as a tree grows by that factor at each level.
    pub(super) fn supply(&mut self, module: &Module, rest: E, arg: E) -> Result<E> {
        let after = self.sub(rest, arg)?;
        let arg = self.zonk(arg)?;
        if !self.is_record(module, arg) { return Ok(after) }
        let after = self.zonk(after)?;
        self.given_fields(module, after, &mut HashMap::default(), 0)
    }

    /// The next argument's type, and what follows it.
    pub(super) fn next_argument(&mut self, module: &Module, t: &mut Telescope, d: usize) -> Result<(E, E)> {
        if !matches!(self.get(t.rest), Pi(..)) { self.whole(t)?; }
        let (dom, rest) = self.function(module, t.rest, d)?;
        Ok((if t.given.is_empty() { dom } else { self.instantiate(dom, &t.given)? }, rest))
    }
    /// [Self::supply] for a call: `rest` is what [Self::next_argument] gave.
    pub(super) fn give(&mut self, module: &Module, t: &mut Telescope, rest: E, arg: E) -> Result<()> {
        t.rest = rest;
        t.given.push(arg);
        let arg = self.zonk(arg)?;
        if !self.is_record(module, arg) { return Ok(()) }
        let after = self.whole(t)?;
        let after = self.zonk(after)?;
        t.rest = self.given_fields(module, after, &mut HashMap::default(), 0)?;
        Ok(())
    }
    /// The type after the arguments so far.
    pub(super) fn whole(&mut self, t: &mut Telescope) -> Result<E> {
        if !t.given.is_empty() { t.rest = self.instantiate(t.rest, &t.given)?; }
        t.given.clear();
        Ok(t.rest)
    }
    fn is_record(&self, module: &Module, x: E) -> bool {
        let Global(ctor, _) = self.head_of(x) else { return false };
        module.built_by(ctor).is_some_and(|of| module.families[&of].eta)
    }

    /// The type that a goal unfolds to, to build a value of it. What the
    /// definitions leave in its arguments goes into every field's type, so
    /// `r.x` becomes what `x` was given there too.
    pub(super) fn built(&mut self, module: &Module, goal: E, d: usize) -> Result<E> {
        let ty = self.whnf(module, goal, d)?;
        if self.head_of(ty) == self.head_of(goal) { return Ok(ty) }
        let ty = self.zonk(ty)?;
        self.given_fields(module, ty, &mut HashMap::default(), 0)
    }

    /// `r.x` as what `x` was given, for each record in a term that shows its fields.
    pub(super) fn fields_shown(&mut self, module: &Module, x: E) -> Result<E> { self.given_fields(module, x, &mut HashMap::default(), 0) }

    fn given_fields(&mut self, module: &Module, x: E, memo: &mut HashMap<E, E>, d: usize) -> Result<E> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.tick(d)?;
        let node = self.get(x).map(|child, _| self.given_fields(module, child, memo, d + 1))?;
        let mut y = self.put(node)?;
        if let App(f, record) = node && let (Global(id, _), params) = self.head_args(f)
            && let Some(&(of, _)) = module.observations.get(&id) && let family = &module.families[&of]
            && family.eta && params.len() == family.params.len()
            && let (Global(ctor, _), given) = self.head_args(record) && module.built_by(ctor) == Some(of)
            && let Some(&field) = given.get(params.len() + (id - of - 2) as usize)
        {
            y = field;
        } else if let App(f, _) = node && matches!(self.get(f), Lam(..)) {
            // Only now does `λ r => P(r.x)` have the record.
            let inside = self.beta(y)?;
            y = self.given_fields(module, inside, memo, d + 1)?;
        }
        memo.insert(x, y);
        Ok(y)
    }

    pub(super) fn apply(&mut self, mut f: E, args: &[E]) -> Result<E> {
        self.levels.charge(args.len())?;
        for &x in args {
            f = self.put(App(f, x))?
        }
        Ok(f)
    }
    // The argument stack is reversed. Consume the saturated prefix only,
    // leaving applications of the result for the head reduction loop.
    /// Which argument of a recursor is taken apart.
    pub(super) fn major(module: &Module, rec: u32) -> Option<usize> {
        let id = module.recursors.get(&rec)?;
        let family = &module.families[id];
        let minors = module.modes.get(id).map_or(0, Vec::len) + family.members as usize;
        let ctors = module.families[&family.first].rec - (family.first + family.members);
        (!family.co).then_some(minors + ctors as usize + family.indices)
    }

    pub(super) fn iota(
        &mut self, module: &Module, rec: u32, level: u32, stack: &mut Vec<E>, d: usize,
    ) -> Result<Option<E>> {
        let Some(&id) = module.recursors.get(&rec) else { return Ok(None) };
        let family = &module.families[&id];
        if family.co { return Ok(None) }
        let first_rec = module.families[&family.first].rec;
        let first_ctor = family.first + family.members;
        let params = module.modes.get(&id).map_or(0, Vec::len);
        let minors = params + family.members as usize;
        let prefix = minors + (first_rec - first_ctor) as usize;
        let arity = prefix + family.indices + 1;
        let Some(extra) = stack.len().checked_sub(arity) else { return Ok(None) };
        let target = self.whnf(module, stack[extra], d + 1)?;
        let (Global(ctor, ls), args) = self.head_args(target) else { return Ok(None) };
        let Some(shape) = ctor.checked_sub(family.first_ctor)
            .and_then(|i| family.ctors.get(i as usize)) else { return Ok(None) };
        ensure(args.len() == params + shape.fields, "constructor arity")?;
        stack[extra..].reverse();
        let inputs = &stack[extra..];
        let minor = inputs[minors + (ctor - first_ctor) as usize];
        let fields = &args[params..];
        let mut value = self.apply(minor, fields)?;
        for &(pos, member, arity) in &shape.children {
            let child = &module.families[&(family.first + member as u32)];
            let ih = self.put(Rec(child.rec, level))?;
            let mut ih = self.apply(ih, &inputs[..prefix])?;
            let mut field = fields[pos];
            let mut domains = vec![];
            if child.indices != 0 || arity != 0 {
                let ty = self.fields(module, ctor, ls, &args[..params + pos])?;
                let Pi(mut dom, _) = self.get(ty) else { return Err("missing field".into()) };
                if arity != 0 {
                    ih = self.shift(ih, arity as u32)?;
                    field = self.shift(field, arity as u32)?;
                    for i in (0..arity).rev() {
                        let Pi(a, b) = self.get(dom) else { return Err("missing child domain".into()) };
                        domains.push((None, a));
                        dom = b;
                        let x = self.put(Var(i as u32))?;
                        field = self.put(App(field, x))?;
                    }
                }
                let (_, spine) = self.head_args(dom);
                ensure(spine.len() == params + child.indices, "child indices")?;
                ih = self.apply(ih, &spine[params..])?;
            }
            let ih = self.put(App(ih, field))?;
            let ih = self.bind(&domains, ih)?;
            value = self.put(App(value, ih))?;
        }
        stack.truncate(extra);
        Ok(Some(value))
    }
    pub(super) fn index_domains(
        &mut self,
        module: &Module,
        id: u32,
        ls: u32,
        params: &[E],
        count: usize,
    ) -> Result<Vec<(Option<SymId>, E)>> {
        let mut t = self.fields(module, id, ls, params)?;
        let mut domains = vec![];
        for _ in 0..count {
            let Pi(a, b) = self.get(t) else {
                return Err("index arity".into());
            };
            domains.push((None, a));
            t = b;
        }
        ensure(matches!(self.get(t), Sort(_)), "family arity")?;
        Ok(domains)
    }
    fn recursor(&mut self, rec: solve::Node, params: &[E], ty: E, body: E) -> Result<E> {
        let mut r = self.put(rec)?;
        for &p in params {
            r = self.put(App(r, p))?
        }
        let motive = self.put(Lam(ty, body))?;
        self.put(App(r, motive))
    }
    pub(super) fn bind(&mut self, ds: &[(Option<SymId>, E)], mut body: E) -> Result<E> {
        for &(name, t) in ds.iter().rev() { body = self.binder(Lam(t, body), name)? }
        Ok(body)
    }
    // The same for an arm, whose parts lie at `start` in the context.
    fn bind_arm(&mut self, ds: &[(Option<SymId>, E)], start: usize, mut body: E) -> Result<E> {
        for (i, &(name, t)) in ds.iter().enumerate().rev() {
            let part = self.parts.iter().find(|p| p.0 == start + i).map(|p| p.1);
            body = self.binder(Lam(t, body), name.or(part))?;
        }
        self.parts.retain(|p| p.0 < start);
        Ok(body)
    }
    pub(super) fn bind_pi(&mut self, ds: &[(Option<SymId>, E)], mut body: E) -> Result<E> {
        for &(name, t) in ds.iter().rev() { body = self.binder(Pi(t, body), name)? }
        Ok(body)
    }
    // The types of a function field's first `arity` arguments.
    fn telescope(&self, mut ty: E, arity: usize) -> Result<Vec<(Option<SymId>, E)>> {
        let mut tele = vec![];
        for _ in 0..arity {
            let Pi(a, b) = self.get(ty) else { return Err("missing child domain".into()) };
            tele.push((None, a));
            ty = b;
        }
        Ok(tele)
    }
    pub(super) fn fields(&mut self, module: &Module, id: u32, ls: u32, args: &[E]) -> Result<E> {
        let mut t = self.import(
            module,
            module.db.borrow().decl_type(id).map_err(|_| "missing constructor")?,
            ls, 0,
        )?;
        for &arg in args {
            let Pi(_, b) = self.get(t) else {
                return Err("bad parameters".into());
            };
            t = self.sub(b, arg)?;
        }
        Ok(t)
    }
}
/// Whether an expression is a name, outside of the scopes that give the name
/// another meaning.
fn refers_to(expr: &s::Node<X>, sym: SymId, scopes: &HashMap<SymId, Vec<Span>>) -> bool {
    matches!(&expr.kind, X::Path(path) if path.len() == 1 && path[0].kind == sym)
        && !scopes.get(&sym).is_some_and(|ranges| ranges.iter().any(|r| r.start <= expr.span.start && expr.span.end <= r.end))
}

impl Elab<'_, '_> {
    // A constructor telescope has no let bindings. Parameters and earlier
    // fields shadow block names in both recursive fields and explicit results.
    fn family_head(&self, head: Index) -> Option<&str> {
        let head = match self.ast[head].kind {
            X::Universes(f, _) => f,
            _ => head,
        };
        let X::Path(path) = &self.ast[head].kind else { return None };
        let name = self.name(head)?;
        // `x ≈ y` is not about a type that is called `Same`.
        if self.has_declared() && self.written_approx(head) { return None }
        self.local(path[0].kind).is_none().then_some(name)
    }

    /// The head of `F<A>(x, y)`, its type arguments and its other arguments.
    fn applied(&self, mut i: Index) -> (Index, &[s::Node<s::Arg>], &[s::Node<s::Arg>]) {
        let (mut types, mut values) = (&[][..], &[][..]);
        if let X::Call(f, args) = &self.ast[i].kind { (i, values) = (*f, args) }
        if let X::Generic(f, args, _) = &self.ast[i].kind { (i, types) = (*f, args) }
        (i, types, values)
    }

    /// The `n` indices that a use of the family `h` ends with. Its parameters
    /// come first and never vary, so generic and instance ones may be left out.
    /// `known` holds the number of parameters and the types of the indices.
    fn family_indices(&mut self, i: Index, h: &s::Header, n: usize, known: Option<(usize, &[E])>) -> Result<Vec<E>> {
        let (head, types, values) = self.applied(i);
        let args: Vec<_> = types.iter().chain(values).map(|a| (a.kind.name.is_none(), a.kind.value)).collect();
        let generic = !types.is_empty();
        if let X::Universes(_, levels) = &self.ast[head].kind {
            ensure(levels.len() == h.universes.len(), "universe arity mismatch")?;
            for (j, &level) in levels.iter().enumerate() {
                let actual = self.level(level, 0)?;
                let expected = self.a.levels.put(k::LevelExpr::param(j as u16))?;
                self.a.levels.unify(actual, expected).map_err(|e| e.at(self.ast[level].span))?;
            }
        }
        let shown = [(true, true), (true, false), (false, true), (false, false)].into_iter()
            .filter(|&(types, _)| types || !generic)
            .map(|(types, insts)| h.params.iter().enumerate()
                .filter(|(_, p)| (types || !p.kind.generic) && (insts || p.kind.mode != Mode::Inst)).collect::<Vec<_>>())
            .find(|ps| ps.len() + n == args.len());
        let shown = shown.filter(|_| args.iter().all(|a| a.0)).ok_or("family arity")?;
        for (&(_, a), &(j, p)) in args.iter().zip(&shown) {
            // The parameters are fixed here, so `_` can only be one of them.
            ensure(
                matches!(self.ast[a].kind, X::Hole(None)) || self.name(a) == Some(self.ast[p.kind.name.kind])
                    && self.ctx.iter().rposition(|x| x.0 == Some(p.kind.name.kind)) == Some(j),
                "nonuniform parameters",
            )?;
        }
        let args = &args[shown.len()..];
        let Some((params, domains)) = known else {
            return args.iter().map(|&(_, a)| self.infer(a, 0).map(|x| x.0)).collect();
        };
        let mut t = self.a.put(Nat)?;
        for &domain in domains.iter().rev() { t = self.a.put(Pi(domain, t))? }
        t = self.a.shift(t, (self.ctx.len() - params) as u32)?;
        let mut out = vec![];
        for &(_, a) in args {
            let Pi(domain, rest) = self.a.get(t) else { return Err("family arity".into()) };
            let x = self.check(a, domain, 0)?;
            t = self.a.sub(rest, x)?;
            out.push(x);
        }
        Ok(out)
    }

    // Only the field's own constructors compete with bare binders once
    // the carrier is known. IHs bypass this test entirely.
    pub(super) fn field_constructor(&mut self, mut ty: E, name: &str, d: usize) -> Result<bool> {
        let builtin = matches!(name, "Zero" | "Succ");
        if self.a.get(ty) == Nat { return Ok(builtin) }
        ty = self.a.whnf(self.module, ty, d)?;
        if self.a.get(ty) == Nat { return Ok(builtin) }
        while let App(f, _) = self.a.get(ty) {
            self.a.tick(d)?;
            ty = f;
        }
        let owns_ctor = |family: &Family| family.ctors.iter().any(|shape| shape.name == name);
        match self.a.get(ty) {
            Global(id, _) if self.module.families.contains_key(&id) =>
                Ok(owns_ctor(&self.module.families[&id])),
            // A type variable has no constructors.
            Var(_) => Ok(false),
            Pi(..) | Sigma(..) | Sort(_) | Unit(_) | Empty(_) | Id(..) | SEq(..) | Squash(_) => Ok(false),
            // A meta or stuck computation may later expose this
            // constructor. Counting it as a binder would lose a test. A type
            // that this module can't name doesn't count: it is loaded because
            // of another one, and then this source is read for that one again.
            _ if builtin || self.module.families.iter().any(|(&id, family)| owns_ctor(family) && self.module.denotes(&family.owner, id)) =>
                Err("ambiguous constructor pattern: specify the field type or rename the binder".into()),
            _ => Ok(false),
        }
    }

    // Record the scope of each field and IH, excluding the arm's constructor
    // head. A bare nested pattern may be a nullary constructor, so until
    // specialization establishes its carrier, conservatively allow shadowing.
    fn arm_scopes(&self, arms: &[s::Node<s::Arm>], scopes: &mut HashMap<SymId, Vec<Span>>) {
        let mut pending = Vec::new();
        for arm in arms {
            if let Pattern::Path(_, Some(fields)) | Pattern::Tuple(fields) = &self.ast[arm.kind.pat].kind {
                pending.extend_from_slice(fields);
            }
            pending.extend_from_slice(arm.kind.ih.as_deref().unwrap_or_default());
            while let Some(pat) = pending.pop() {
                match &self.ast[pat].kind {
                    Pattern::Path(_, Some(fields)) | Pattern::Tuple(fields) =>
                        pending.extend_from_slice(fields),
                    Pattern::Field(_, p) => pending.push(*p),
                    Pattern::Path(path, None) if path.len() == 1 =>
                        scopes.entry(path[0].kind).or_default().push(self.ast[arm.kind.body].span),
                    _ => {}
                }
            }
        }
    }

    // A path denotes a header binding only outside all inner scopes of
    // that symbol. Let bindings start after their own initializer.
    fn recursive_scopes(
        &self, arms: &[s::Node<s::Arm>], nodes: &[s::Node<X>],
    ) -> HashMap<SymId, Vec<Span>> {
        let mut scopes = HashMap::default();
        self.arm_scopes(arms, &mut scopes);
        for node in nodes {
            match &node.kind {
                X::Match(_, _, _, nested) => self.arm_scopes(nested, &mut scopes),
                X::If { capture: Some(name), yes, no, .. } => scopes.entry(name.kind).or_default()
                    .extend([yes, no].map(|&x| self.ast[x].span)),
                X::Lambda(params, body) => for p in params {
                    scopes.entry(p.kind.name.kind).or_default().push(self.ast[*body].span);
                },
                X::Block(stmts, _) => for &stmt in stmts {
                    match self.ast[stmt].kind {
                        s::Stmt::Bind { name, value, .. } => scopes.entry(name.kind).or_default()
                            .push(Span { start: self.ast[value].span.end, end: node.span.end }),
                        s::Stmt::For { capture, body, .. } => scopes.entry(capture.kind).or_default()
                            .push(self.ast[body].span),
                        _ => {}
                    }
                },
                _ => {}
            }
        }
        scopes
    }

    /// `match x { … }`, given its place in the source.
    pub(super) fn cases(&mut self, i: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        self.cases_at(i, expected, d).map_err(|mut e| {
            // In `let ⟨a, b⟩ := x;` and `λ ⟨a, b⟩ => …`, the pattern comes first.
            if e.span.end == 0 && let X::Match(x, _, _, arms) = &self.ast[i].kind && let [arm] = &arms[..] && self.ast[arm.kind.pat].span.start <= self.ast[*x].span.start
                && let Some(other) = e.shown.as_ref().and_then(|text| text.strip_prefix(MISSING)?.strip_prefix(" for ")) {
                e.shown = Some(format!("this pattern doesn't fit {other}. Use a `match`, with an arm for each case").into());
                return e.at(self.ast[arm.kind.pat].span)
            }
            e
        })
    }

    fn cases_at(&mut self, i: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let ast = self.ast;
        let X::Match(scrutinee, names, annotation, arms) = &ast[i].kind else { unreachable!() };
        let (scrutinee, annotation) = (*scrutinee, *annotation);
        let equation = ast.equation(i);
        if let Some(name) = equation {
            let h = &ast[name.kind];
            if annotation.is_some() { return Err(tactics::err(format!("`match {h}: …` can't have a type after `as`. Leave out `as`, or `{h}: `")).at(name.span)) }
        }
        let apart = self.proving && ast.takes_apart(i);
        if !apart && let Some(found) = self.known_case(i, expected, d)? { return Ok(found) }
        if !apart && let X::Tuple(xs) = &self.ast[scrutinee].kind && xs.len() > 1
            && !arms.iter().any(|a| matches!(&self.ast[a.kind.pat].kind, Pattern::Tuple(ps) if self.by_name(ps)))
            && (arms.iter().any(|a| matches!(self.ast[a.kind.pat].kind, Pattern::Tuple(_)))
                || matches!(&arms[..], [a] if matches!(self.ast[a.kind.pat].kind, Pattern::Wild)))
        {
            ensure(names.is_empty() && annotation.is_none(), "a match on several values infers its motive")?;
            if let Some(name) = equation {
                return Err(tactics::err(format!("`match {}: …` takes one value. Match on the others inside the arms", ast[name.kind])).at(name.span))
            }
            let values = xs.iter().map(|&x| self.infer(x, d)).collect::<Result<Vec<_>>>()?;
            return self.several(scrutinee, &values, (None, false), arms, expected, d);
        }
        let (x, ty) = self.infer(scrutinee, d)?;
        if apart && let Some(found) = self.named_parts((x, ty), &arms[0].kind, expected, d)? { return Ok(found) }
        for arm in arms { self.order_parts(arm.kind.pat, ty)?; }
        let ty = self.a.whnf(self.module, ty, d)?;
        let name = equation;
        let expected = if name.is_some() { Some(self.match_goal(expected)?) } else { expected };
        if annotation.is_none() && let Some(goal) = expected
            && let Some((value, inside, bound)) = self.bind_values(&[(x, ty)], name, goal, true, false, d)?
        {
            let result = self.cases_of(scrutinee, value[0], (None, bound.written), names, arms, annotation, Some(inside), d);
            return Ok((self.unbind_values(result.map(|r| r.0), bound)?, goal))
        }
        self.cases_of(scrutinee, (x, ty), (name, false), names, arms, annotation, expected, d)
    }

    /// A match on a value. `equation` is a name for what each arm knows about
    /// it, if the value is a variable. `written` says that the goal has a call
    /// written out that goes on with this value.
    #[allow(clippy::too_many_arguments)]
    fn cases_of(
        &mut self, scrutinee: Index, (x, ty): (E, E), about: (Option<s::Name>, bool), names: &[s::Name], arms: &[s::Node<s::Arm>],
        annotation: Option<Index>, expected: Option<E>, d: usize,
    ) -> Result<(E, E)> {
        // A last arm that names the whole value, as `other => …`.
        if names.is_empty() && annotation.is_none() && arms.iter().all(|a| a.kind.ih.is_none())
            && let Some(last) = arms.last()
            && let Pattern::Path(path, None) = &self.ast[last.kind.pat].kind
            && let [name] = path.as_slice()
            && matches!(self.field_constructor(ty, self.ast[name.kind], d), Ok(false))
        {
            return self.several(scrutinee, &[(x, ty)], about, arms, expected, d);
        }
        let goal = self.match_goal(expected)?;
        // Abstract the selected telescope in context order. Each domain
        // may mention any earlier generalized parameter.
        let mut selected = vec![];
        for name in names {
            ensure(annotation.is_none() && expected.is_some(), "expected generalized goal")?;
            let (index, dom) = self.local(name.kind).ok_or("unknown generalizing local")?;
            ensure(self.a.get(x) != Var(index as u32) && self.visible(name.kind).is_none()
                && !selected.iter().any(|g: &General| g.index == index), "invalid generalizing local")?;
            selected.push(General { index, name: Some(name.kind), ty: dom, follows: false });
        }
        // Direct recursive calls may pass new accumulators. Only
        // abstract changed explicit arguments, so a named IH in an
        // ordinary match retains its original type. The parser appends
        // child expressions before their containing arm body. A written list
        // adds to these.
        if annotation.is_none() && expected.is_some()
            && let Some((h, target)) = self.function
            && h.params.len() <= u64::BITS as usize
            && target == scrutinee && h.params.len() == self.ctx.len() && h.params.len() > 1
            && let Var(parent) = self.a.get(x)
            && let Some(last) = arms.last()
        {
            let parent = h.params.len() - 1 - parent as usize;
            let mut changed = self.changed_parameters(h, parent, scrutinee, last.kind.body, arms)?;
            let named: Vec<_> = selected.iter().map(|g| h.params.len() - 1 - g.index).collect();
            if changed != 0 { for &i in &named { changed |= 1 << i } }
            for (i, p) in h.params.iter().enumerate() {
                if changed & (1 << i) != 0 && !named.contains(&i) {
                    selected.push(General { index: h.params.len() - 1 - i, name: Some(p.kind.name.kind), ty: self.ctx[i].1, follows: false });
                }
            }
        }
        // Whatever is known about the value should hold of its cases, and so on
        // for what is known about that.
        if annotation.is_none() && expected.is_some() && let Var(at) = self.a.get(x) {
            let n = self.ctx.len();
            let at = n - 1 - at as usize;
            let mut chosen: Vec<_> = selected.iter().map(|g| n - 1 - g.index).chain([at]).collect();
            for i in chosen.iter().min().unwrap() + 1..n {
                if i == at { continue }
                let (name, ty) = self.ctx[i];
                // A solved hole can mention what its solution doesn't.
                let ty = self.a.zonk(ty)?;
                let mut follows = false;
                for &j in &chosen { follows = follows || j < i && self.a.depends_on(ty, (i - j - 1) as u32, d)?; }
                if !follows { continue }
                if let Some(g) = selected.iter_mut().find(|g| n - 1 - g.index == i) { (g.ty, g.follows) = (ty, true); continue }
                selected.push(General { index: n - 1 - i, name, ty, follows });
                chosen.push(i);
            }
        }
        selected.sort_unstable_by_key(|g| std::cmp::Reverse(g.index));
        let (result, leaves) = self.with_general((scrutinee, (x, ty), goal, expected, annotation), about, arms, &selected, None, d)?;
        // What no arm uses is left out again. Otherwise a fact in scope would
        // change the term, and with it what the same `match` elsewhere is.
        if leaves.is_empty() || !selected.iter().any(|g| g.follows) || arms.iter().any(|a| a.kind.ih.is_some())
            || self.function.is_some_and(|(_, target)| target == scrutinee) && self.recursive_parent.is_some() { return Ok(result) }
        // The arms may have filled holes in all of these.
        let mut leaves = leaves.into_iter().map(|x| self.a.zonk(x)).collect::<Result<Vec<_>>>()?;
        let goal = self.a.zonk(goal)?;
        for g in &mut selected { g.ty = self.a.zonk(g.ty)?; }
        let mut used: Vec<_> = selected.iter().map(|g| !g.follows).collect();
        for &leaf in &leaves { self.mark_used(leaf, &mut used, d)?; }
        for i in (0..used.len()).rev() {
            // An earlier one is needed for the types of those that stay.
            for j in i + 1..used.len() {
                used[i] = used[i] || used[j] && self.a.depends_on(selected[j].ty, (selected[i].index - selected[j].index - 1) as u32, d)?;
            }
            let at = selected[i].index as u32;
            used[i] = used[i] || self.a.mentions(goal, at, d)?;
        }
        if used.iter().all(|&u| u) { return Ok(result) }
        for leaf in &mut leaves { *leaf = self.without_unused(*leaf, &used)?; }
        let selected: Vec<_> = selected.into_iter().zip(&used).filter(|(_, u)| **u).map(|(g, _)| g).collect();
        Ok(self.with_general((scrutinee, (x, ty), goal, expected, annotation), about, arms, &selected, Some(leaves), d)?.0)
    }

    /// Which of the arguments of a function its body mentions.
    fn mark_used(&mut self, mut x: E, used: &mut [bool], d: usize) -> Result<()> {
        for _ in 0..used.len() {
            let Lam(_, body) = self.a.get(x) else { return Err("expected generalized arm".into()) };
            x = body;
        }
        for (i, u) in used.iter_mut().rev().enumerate() { *u = *u || self.a.depends_on(x, i as u32, d)?; }
        Ok(())
    }

    /// A function without the arguments that it doesn't use.
    fn without_unused(&mut self, x: E, used: &[bool]) -> Result<E> {
        let [first, rest @ ..] = used else { return Ok(x) };
        let Lam(dom, body) = self.a.get(x) else { return Err("expected generalized arm".into()) };
        let body = self.without_unused(body, rest)?;
        if !first { return self.a.sub(body, E::NAT) }
        let name = self.a.labelled(x);
        self.a.binder(Lam(dom, body), name)
    }

    /// A match whose arms are functions of what is `selected`, or that match
    /// with these arms.
    #[allow(clippy::type_complexity)]
    fn with_general(
        &mut self, (scrutinee, (x, ty), goal, expected, annotation): (Index, (E, E), E, Option<E>, Option<Index>), (equation, written): (Option<s::Name>, bool),
        arms: &[s::Node<s::Arm>], selected: &[General], known: Option<Vec<E>>, d: usize,
    ) -> Result<((E, E), Vec<E>)> {
        let mut general = vec![];
        let mut args = vec![];
        let mut domains = vec![];
        let mut varied = 0;
        for &General { index, name, ty: dom, .. } in selected {
            let lifted = self.a.shift(dom,index as u32+1)?;
            domains.push(self.a.abstract_vars(lifted,&args)?);
            args.push(self.a.put(Var(index as u32))?);
            let pos = self.ctx.len() - 1 - index;
            general.push((name, self.facts.contains(&pos), pos));
            if self.ctx.len() <= 64 { varied |= 1 << pos; }
        }
        let mut goal = goal;
        if !args.is_empty() {
            goal = self.a.abstract_vars(goal,&args)?;
            for dom in domains.into_iter().rev() { goal = self.a.put(Pi(dom,goal))?; }
        }
        let dependent = if let Var(i) = self.a.get(x) { let goal = self.a.zonk(goal)?; self.a.mentions(goal, i, d)? } else { false };
        let recursive = self.function.is_some_and(|(_, target)| target == scrutinee);
        let below = self.deep && recursive && annotation.is_none() && expected.is_some();
        if below { goal = self.with_below((x, ty), goal, d)?; }
        // Keep the common nondependent two-arm case allocation-free
        // with respect to the pattern matrix.
        if annotation.is_none() && self.a.get(ty) == Nat && self.a.get(goal) == Nat && known.is_none()
            && let [z, s] = arms
            && z.kind.ih.is_none() && s.kind.ih.is_none()
            && let Pattern::Path(zp, None) = &self.ast[z.kind.pat].kind
            && zp.len() == 1 && self.ast[zp[0].kind] == "Zero"
            && let Pattern::Path(sp, Some(ps)) = &self.ast[s.kind.pat].kind
            && sp.len() == 1 && self.ast[sp[0].kind] == "Succ" && ps.len() == 1
            && let Pattern::Path(path, None) = &self.ast[ps[0]].kind
            && let [pred] = path.as_slice()
            && !self.field_constructor(ty, self.ast[pred.kind], d)?
        {
            let base = self.arm_body(z.kind.body, goal, d)?;
            let motive = self.a.put(Lam(ty, goal))?;
            let k = self.a.put(Var(0))?;
            let ih = self.a.put(App(motive, k))?;
            let saved = self.children.len();
            self.nat_child(x, self.function.is_some_and(|(_, i)| i == scrutinee), 0);
            self.ctx.push((Some(pred.kind), ty));
            if self.module.record_info {
                self.bind_ctx_span(self.ctx.len() - 1, pred.kind, pred.span);
            }
            self.ctx.push((None, ih));
            let step = self.arm_body(s.kind.body, goal, d)?;
            self.children.truncate(saved);
            self.ctx.truncate(self.ctx.len() - 2);
            let step = self.a.put(Lam(ih, step))?;
            let step = self.a.binder(Lam(ty, step), Some(pred.kind))?;
            return Ok(((self.a.put(ElimNat(motive, base, step, x))?, goal), vec![]));
        }
        if args.is_empty() && !dependent && equation.is_none() && !self.proving { self.no_outer_value(scrutinee, arms)?; }
        let mut rows = vec![];
        for (i, arm) in arms.iter().enumerate() {
            let pat = arm.kind.pat;
            let test = match &self.ast[pat].kind {
                Pattern::Wild => {
                    ensure(i + 1 == arms.len() && arm.kind.ih.is_none(), "wildcard must be final")?;
                    None
                }
                Pattern::Nat(n) => {
                    ensure(arm.kind.ih.is_none(), "unexpected IH on literal")?;
                    Some(Test::Nat(natural(self.ast[*n])?))
                }
                Pattern::Path(..) => Some(Test::Path(pat)),
                Pattern::Tuple(_) => Some(Test::Tuple(pat, 0)),
                Pattern::Field(..) | Pattern::Rest => return Err(tactics::err("a pattern with a name stands inside the pattern of a constructor or of a tuple")),
            };
            rows.push(Row { arm: i, test, columns: vec![], bindings: vec![] });
        }
        let mut matrix = Matrix {
            arms, nat_motive: None, rebind: vec![], first: self.splits.len(), used: vec![false; arms.len()],
            general, varied, recursive, below, dependent, written, values: vec![],
            equation: self.place_of(x).and_then(|pos| Some((equation?, pos))),
            inferred: expected.is_none().then_some(goal),
            case: vec![], others: 0, failed: vec![], leaves: vec![], known: known.map(Vec::into_iter),
        };
        let mut result = self.split((x, ty), rows, goal, annotation, &mut matrix, d)?;
        matrix.all_proved()?;
        if below { result = self.a.put(Fst(result))?; }
        ensure(matrix.used.iter().all(|&u| u), "duplicate arm or unreachable pattern")?;
        let result = if args.is_empty() { (result, self.a.zonk(goal)?) } else { (self.a.apply(result, &args)?, expected.unwrap()) };
        Ok((result, matrix.leaves))
    }

    /// `ih` is this `match` for a smaller value. There, an arm that names the
    /// value would still get the one from outside, and not the smaller one.
    fn no_outer_value(&self, scrutinee: Index, arms: &[s::Node<s::Arm>]) -> Result<()> {
        let ast = self.ast;
        let named = |&p: &s::PatId| match &ast[p].kind { Pattern::Path(path, None) if let [n] = &path[..] => Some(ast[n.kind]), _ => None };
        let Some(result) = arms.iter().flat_map(|a| a.kind.ih.iter().flatten()).find_map(named) else { return Ok(()) };
        let (X::Path(path), Some(last)) = (&ast[strip_wrappers(ast, scrutinee)].kind, arms.last()) else { return Ok(()) };
        let [name] = path.as_slice() else { return Ok(()) };
        let nodes = &ast.exprs[scrutinee.0 as usize + 1..=last.kind.body.0 as usize];
        let scopes = self.recursive_scopes(arms, nodes);
        let Some(at) = nodes.iter().find(|x| refers_to(x, name.kind, &scopes)) else { return Ok(()) };
        let value = ast[name.kind];
        let call = match self.function {
            Some((h, target)) if target == scrutinee => format!("call `{}` itself", ast[h.name.kind]),
            _ => "make this a function that calls itself,".into(),
        };
        Err(tactics::err(format!("`{value}` is the value from outside this `match`, also in the recursive result `{result}`. \
            If you mean that one, name it before the `match`: `let whole := {value};`. \
            If you mean the value at this point, {call} instead of using `with ({result})`")).at(at.span))
    }

    /// Where the context has a value that is a variable.
    fn place_of(&self, x: E) -> Option<usize> {
        if let Var(i) = self.a.get(x) { Some(self.ctx.len() - 1 - i as usize) } else { None }
    }

    pub(super) fn match_goal(&mut self, expected: Option<E>) -> Result<E> {
        if let Some(t) = expected { return Ok(t) }
        let level = self.a.levels.fresh(None)?;
        let sort = self.a.put(Sort(level))?;
        self.implicit(sort)
    }

    // Which parameters do the recursive calls in these arms change, apart
    // from the one the recursion descends on?
    fn changed_parameters(
        &self, h: &s::Header, parent: usize, scrutinee: Index, last: Index, arms: &[s::Node<s::Arm>],
    ) -> Result<u64> {
        let mut changed = 0u64;
        let nodes = if last == scrutinee { recursion::inside(self.ast, last) } else { &self.ast.exprs[scrutinee.0 as usize + 1..=last.0 as usize] };
        let scopes = self.recursive_scopes(arms, nodes);
        let refers_to = |id: Index, sym| refers_to(&self.ast[id], sym, &scopes)
            || matches!(&self.ast[id].kind, X::Path(path) if sym == h.name.kind && path.len() > 1 && self.is_own(path));
        for node in nodes {
            if let X::Call(f, args) = &node.kind && refers_to(*f, h.name.kind) {
                let (inputs, _) = self.recursive_inputs(h, args)?;
                for (i, (p, input)) in h.params.iter().zip(inputs).enumerate() {
                    if i != parent && matches!(p.kind.mode, Mode::Explicit | Mode::Mut)
                        && !input.is_some_and(|x| refers_to(strip_wrappers(self.ast, x), p.kind.name.kind))
                    {
                        changed |= 1 << i;
                    }
                }
            }
        }
        Ok(changed)
    }

    // The value among several that every recursive call takes a part of, which
    // the tests start with. Tests in another order could not give the result.
    fn descending(&self, positions: &[usize], arms: &[s::Node<s::Arm>]) -> Result<Option<usize>> {
        let (Some((h, scrutinee)), Some(last)) = (self.function, arms.last()) else { return Ok(None) };
        let nodes = &self.ast.exprs[scrutinee.0 as usize + 1..=last.kind.body.0 as usize];
        let is = |id: Index, sym| matches!(&self.ast[id].kind, X::Path(path) if path.len() == 1 && path[0].kind == sym);
        let calls: Vec<_> = nodes.iter().filter_map(|n| match &n.kind {
            X::Call(f, args) if is(*f, h.name.kind) => Some((n.span, args)),
            _ => None,
        }).collect();
        if calls.is_empty() { return Ok(None) }
        for (column, &pos) in positions.iter().enumerate() {
            let mut all = true;
            for &(span, args) in &calls {
                let arm = arms.iter().find(|a| {
                    let body = self.ast[a.kind.body].span;
                    body.start <= span.start && span.end <= body.end
                });
                let Some(Pattern::Tuple(ps)) = arm.map(|a| &self.ast[a.kind.pat].kind) else { all = false; break };
                let mut todo = match ps.get(column).map(|&p| &self.ast[p].kind) {
                    Some(Pattern::Path(_, Some(fields))) => fields.clone(),
                    _ => vec![],
                };
                let mut parts = vec![];
                while let Some(p) = todo.pop() {
                    match &self.ast[p].kind {
                        Pattern::Path(_, Some(fields)) | Pattern::Tuple(fields) => todo.extend(fields),
                        Pattern::Field(_, p) => todo.push(*p),
                        Pattern::Path(path, None) if let [name] = path.as_slice() => parts.push(name.kind),
                        _ => {}
                    }
                }
                let (inputs, _) = self.recursive_inputs(h, args)?;
                all &= inputs.get(pos).copied().flatten().is_some_and(|x| {
                    let mut x = strip_wrappers(self.ast, x);
                    // A part that is a function gives a part at each argument.
                    while let X::Call(f, _) = &self.ast[x].kind { x = strip_wrappers(self.ast, *f) }
                    parts.iter().any(|&p| is(x, p))
                });
            }
            if all { return Ok(Some(pos)) }
        }
        Ok(None)
    }

    // `match (a, b) { (p, q) => e, _ => f }` tests the values together, in
    // the order of the arms. A value that is not a local variable is bound
    // first, so every column of the matrix is a context position.
    fn several(
        &mut self, scrutinee: Index, xs: &[(E, E)], (equation, written): (Option<s::Name>, bool), arms: &[s::Node<s::Arm>], expected: Option<E>, d: usize,
    ) -> Result<(E, E)> {
        let goal = self.match_goal(expected)?;
        if let Some((xs, inner, bound)) = self.bind_values(xs, None, goal, expected.is_some(), true, d)? {
            let result = self.several_variables(scrutinee, &xs, (equation, written || bound.written), arms, expected.map(|_| inner), inner, d);
            return Ok((self.unbind_values(result, bound)?, self.a.zonk(goal)?))
        }
        Ok((self.several_variables(scrutinee, xs, (equation, written), arms, expected, goal, d)?, self.a.zonk(goal)?))
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn several_variables(
        &mut self, scrutinee: Index, xs: &[(E, E)], (equation, written): (Option<s::Name>, bool), arms: &[s::Node<s::Arm>], expected: Option<E>, inner: E, d: usize,
    ) -> Result<E> {
        let positions: Vec<_> = xs.iter().map(|x| self.place_of(x.0).unwrap()).collect();
        let shown = self.a.zonk(inner)?;
        let mut dependent = matches!(arms, [arm] if arm.kind.pat == s::PatId::WILD);
        for &(x, _) in xs { if let Var(i) = self.a.get(x) { dependent = dependent || self.a.mentions(shown, i, d)?; } }
        let mut rows = vec![];
        let (mut open, mut unsettled) = (vec![], None);
        for (i, arm) in arms.iter().enumerate() {
            ensure(arm.kind.ih.is_none(), "a match on several values has no separate hypotheses")?;
            let mut row = Row { arm: i, test: None, columns: vec![], bindings: vec![] };
            match &self.ast[arm.kind.pat].kind {
                // Alone, it stands for each constructor of each value.
                Pattern::Wild if arms.len() == 1 => row.columns.extend(positions.iter().map(|&pos| (pos, Test::Each))),
                Pattern::Wild => ensure(i + 1 == arms.len(), "wildcard must be final")?,
                pat => {
                    let ps = match pat {
                        _ if xs.len() == 1 => std::slice::from_ref(&arm.kind.pat),
                        Pattern::Tuple(ps) => ps,
                        _ => return Err("expected a pattern for each value".into()),
                    };
                    ensure(ps.len() == xs.len(), "pattern arity")?;
                    for (&p, &pos) in ps.iter().zip(&positions) {
                        match &self.ast[p].kind {
                            Pattern::Wild => {}
                            Pattern::Nat(n) => row.columns.push((pos, Test::Nat(natural(self.ast[*n])?))),
                            Pattern::Path(path, None) if let [name] = path.as_slice() => {
                                let ty = self.a.shift(self.ctx[pos].1, (self.ctx.len() - pos) as u32)?;
                                match self.field_constructor(ty, self.ast[name.kind], d) {
                                    Ok(false) => row.bindings.push((pos, *name)),
                                    Ok(true) => row.columns.push((pos, Test::Path(p))),
                                    // An earlier test may still settle the type.
                                    Err(e) => {
                                        row.columns.push((pos, Test::Path(p)));
                                        if i == 0 { open.push(pos); unsettled = Some(e); }
                                    }
                                }
                            }
                            Pattern::Path(..) => row.columns.push((pos, Test::Path(p))),
                            Pattern::Tuple(_) if self.only_value(p, self.ctx[pos].1, d)? => {}
                            Pattern::Tuple(_) => row.columns.push((pos, Test::Tuple(p, 0))),
                            Pattern::Field(..) | Pattern::Rest => return Err(tactics::err("a pattern with a name stands inside the pattern of a constructor or of a tuple")),
                        }
                    }
                }
            }
            rows.push(row);
        }
        let mut matrix = Matrix {
            arms, nat_motive: None, rebind: vec![], first: self.splits.len(), used: vec![false; arms.len()],
            general: vec![], varied: 0, below: false, dependent, written, values: if xs.len() > 1 { positions.clone() } else { vec![] }, equation: equation.map(|name| (name, positions[0])),
            recursive: self.function.is_some_and(|(_, target)| target == scrutinee),
            inferred: expected.is_none().then_some(inner),
            case: vec![], others: 0, failed: vec![], leaves: vec![], known: None,
        };
        let first = rows.first().and_then(|r| r.columns.iter().find(|c| !open.contains(&c.0))).map(|c| c.0);
        if let (None, Some(e)) = (first, unsettled) { return Err(e) }
        let first = if matrix.recursive && first.is_some() { self.descending(&positions, arms)?.or(first) } else { first };
        let result = if let Some(pos) = first {
            self.split_together(scrutinee, pos, rows, inner, &mut matrix, d)?
        } else {
            self.specialized_branch(&Rows::new(self.ast, rows), Case { name: "", labels: &[], fields: 0, ih: 0, origin: None }, inner, &mut matrix, d, &[])?
        };
        matrix.all_proved()?;
        ensure(matrix.used.iter().all(|&u| u), "duplicate arm or unreachable pattern")?;
        Ok(result)
    }

    // `x` with what is known about its holes.
    pub(super) fn settled(&mut self, x: E) -> Result<E> {
        if !self.pending.is_empty() { self.resolve_known()?; }
        self.a.zonk(x)
    }

    // Split the first tested value. Whatever depends on it, and each argument
    // that a recursive call changes, moves into the motive.
    fn split_together(
        &mut self, scrutinee: Index, pos: usize, mut rows: Vec<Row>, goal: E, matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<E> {
        let end = self.ctx.len();
        let mut changed = 0;
        if matrix.recursive && matrix.inferred.is_none()
            && let Some((h, _)) = self.function && h.params.len() == end && end <= u64::BITS as usize
            && let Some(last) = matrix.arms.last()
        {
            changed = self.changed_parameters(h, pos, scrutinee, last.kind.body, matrix.arms)?;
        }
        // An arm of `Kind(o)` says what `o` is, so what comes after it and is about
        // `o` changes too.
        let ty = self.a.whnf(self.module, self.ctx[pos].1, d)?;
        let (head, args) = self.a.head_args(ty);
        let count = if let Global(id, _) = head { self.module.families.get(&id).map_or(0, |f| f.indices) } else { 0 };
        let indices: Vec<_> = args[args.len() - count.min(args.len())..].iter()
            .filter_map(|&x| if let Var(k) = self.a.get(x) { pos.checked_sub(1 + k as usize) } else { None }).collect();
        for i in 0..end {
            if i == pos { continue }
            for j in (0..i).filter(|&j| j == pos || j < 64 && changed & 1 << j != 0 || i > pos && indices.contains(&j)) {
                if self.a.depends_on(self.ctx[i].1, (i - j - 1) as u32, d)? {
                    ensure(i < 64, "too many parameters")?;
                    changed |= 1 << i;
                    break
                }
            }
        }
        for j in (0..pos).filter(|&j| j < 64 && changed & 1 << j != 0) {
            if self.a.depends_on(self.ctx[pos].1, (pos - j - 1) as u32, d)? { return Err("fixed recursive parameter depends on accumulator".into()) }
        }
        matrix.varied = changed;
        matrix.rebind = (0..end.min(64)).filter(|&i| changed & 1 << i != 0).collect();
        let (mut args, mut domains) = (vec![], vec![]);
        for &i in &matrix.rebind {
            let lift = (end - i) as u32;
            let dom = self.a.shift(self.ctx[i].1, lift)?;
            domains.push(self.a.abstract_vars(dom, &args)?);
            args.push(self.a.put(Var(lift - 1))?);
        }
        let mut target = if args.is_empty() { goal } else { self.a.abstract_vars(goal, &args)? };
        for dom in domains.into_iter().rev() { target = self.a.put(Pi(dom, target))?; }
        for row in &mut rows {
            row.test = row.columns.iter().position(|c| c.0 == pos).map(|i| row.columns.remove(i).1);
        }
        let lift = (end - pos) as u32;
        let x = self.a.put(Var(lift - 1))?;
        let ty = self.a.shift(self.ctx[pos].1, lift)?;
        self.order_rows(&rows, ty)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        matrix.below = self.deep && matrix.recursive && matrix.inferred.is_none();
        let below = matrix.below;
        if below { target = self.with_below((x, ty), target, d)?; }
        let mut result = self.split((x, ty), rows, target, None, matrix, d)?;
        if below { result = self.a.put(Fst(result))?; }
        matrix.rebind = vec![];
        self.a.apply(result, &args)
    }

    // A function can call itself on a part of a part, as in
    // `Cons(a, Cons(b, rest)) => f(rest)`. The hypotheses only cover the direct
    // parts, so such a function computes its results at all parts along with
    // its own. This is the type of both: the goal at `x`, and for each direct
    // part again the goal there and what lies below.
    fn with_below(&mut self, (x, ty): (E, E), goal: E, d: usize) -> Result<E> {
        let level = self.carrier_level(goal, d)?;
        let sort = self.a.put(Sort(level))?;
        let up = self.carrier_level(sort, d)?;
        let at = self.a.abstract_vars(goal, &[x])?;
        let at = self.a.put(Lam(ty, at))?;
        let sorts = self.a.put(Lam(ty, sort))?;
        let nothing = self.a.put(Unit(level))?;
        let below = if self.a.get(ty) == Nat {
            let (k, ih) = (self.a.put(Var(1))?, self.a.put(Var(1))?);
            let at = self.a.shift(at, 2)?;
            let at = self.a.put(App(at, k))?;
            let both = self.a.put(Sigma(at, ih))?;
            let step = self.a.put(Lam(sort, both))?;
            let step = self.a.put(Lam(ty, step))?;
            self.a.put(ElimNat(sorts, nothing, step, x))?
        } else {
            let (Global(id, ls), params) = self.a.head_args(ty) else { return Err("expected inductive".into()) };
            let family = self.module.families.get(&id).ok_or("unknown family")?;
            ensure(family.members == 1 && family.indices == 0 && !family.co, "expected recursive child")?;
            let rec = self.a.levels.rec(family.rec, ls, up)?;
            let rec = self.a.put(rec)?;
            let mut r = self.a.apply(rec, &params)?;
            r = self.a.put(App(r, sorts))?;
            for (k, shape) in family.ctors.iter().enumerate() {
                let start = self.ctx.len();
                let mut t = self.a.fields(self.module, family.first_ctor + k as u32, ls, &params)?;
                for _ in 0..shape.fields {
                    let Pi(dom, cod) = self.a.get(t) else { return Err("missing field".into()) };
                    self.ctx.push((None, dom));
                    t = cod;
                }
                for (i, &(pos, _, arity)) in shape.children.iter().enumerate() {
                    // The part, and the type below it, at the field's arguments.
                    let dom = self.a.shift(self.ctx[start + pos].1, (shape.fields + i - pos) as u32)?;
                    let tele = self.a.telescope(dom, arity)?;
                    let ih = self.a.bind_pi(&tele, sort)?;
                    self.ctx.push((None, ih));
                }
                let width = self.ctx.len() - start;
                let mut all = None;
                for (i, &(pos, _, arity)) in shape.children.iter().enumerate().rev() {
                    let dom = self.a.shift(self.ctx[start + pos].1, (width - pos) as u32)?;
                    let tele = self.a.telescope(dom, arity)?;
                    let mut part = self.a.put(Var((width - 1 - pos + arity) as u32))?;
                    let mut rest = self.a.put(Var((width - 1 - shape.fields - i + arity) as u32))?;
                    for j in (0..arity as u32).rev() {
                        let v = self.a.put(Var(j))?;
                        part = self.a.put(App(part, v))?;
                        rest = self.a.put(App(rest, v))?;
                    }
                    let at = self.a.shift(at, (width + arity) as u32)?;
                    let at = self.a.put(App(at, part))?;
                    let rest = self.a.shift(rest, 1)?;
                    let both = self.a.put(Sigma(at, rest))?;
                    let both = self.a.bind_pi(&tele, both)?;
                    all = Some(match all {
                        None => both,
                        Some(all) => { let all = self.a.shift(all, 1)?; self.a.put(Sigma(both, all))? }
                    });
                }
                let minor = self.a.bind(&self.ctx[start..], all.unwrap_or(nothing))?;
                self.ctx.truncate(start);
                r = self.a.put(App(r, minor))?;
            }
            self.a.put(App(r, x))?
        };
        let below = self.a.shift(below, 1)?;
        self.a.put(Sigma(goal, below))
    }

    // The value of an arm, together with the hypotheses of its constructor.
    fn pair_below(&mut self, both: E, value: E, ih: usize, d: usize) -> Result<E> {
        let Sigma(_, rest) = self.a.get(both) else { return Err("expected Sigma".into()) };
        let mut ty = self.a.sub(rest, value)?;
        let mut types = vec![];
        for i in (0..ih as u32).rev() {
            ty = self.a.whnf(self.module, ty, d)?;
            if i == 0 { break }
            types.push(ty);
            let Sigma(_, rest) = self.a.get(ty) else { return Err("expected Sigma".into()) };
            let v = self.a.put(Var(i))?;
            ty = self.a.sub(rest, v)?;
        }
        let mut all = if ih == 0 {
            let ty = self.a.whnf(self.module, ty, d)?;
            let Unit(level) = self.a.get(ty) else { return Err("expected Unit".into()) };
            self.a.put(Triv(level))?
        } else { self.a.put(Var(0))? };
        for (i, ty) in types.into_iter().rev().enumerate() {
            let v = self.a.put(Var(i as u32 + 1))?;
            all = self.a.put(Pair(ty, v, all))?;
        }
        self.a.put(Pair(both, value, all))
    }

    // Check an arm of a split that may also collect what lies below.
    #[allow(clippy::too_many_arguments)]
    fn collected(
        &mut self, rows: &Rows<'_>, ctor: Case<'_>, refined: Option<Refined>,
        goal: E, below: bool, matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<E> {
        if !below { return self.branch(rows, ctor, refined, goal, matrix, d) }
        let both = self.a.whnf(self.module, goal, d)?;
        let Sigma(goal, _) = self.a.get(both) else { return Err("expected Sigma".into()) };
        let value = self.branch(rows, ctor, refined, goal, matrix, d)?;
        self.pair_below(both, value, ctor.ih, d)
    }

    // Splitting a part whose results are at hand gives those of its own parts.
    fn part_children(&mut self, x: E, start: usize, parts: &[(usize, u16, usize)]) {
        let Var(i) = self.a.get(x) else { return };
        let pos = start - 1 - i as usize;
        let Some(parent) = self.children.iter().find(|c| c.field == pos && c.arity == 0 && c.below.is_some()).cloned() else { return };
        for (k, &(field, _, arity)) in parts.iter().enumerate() {
            let mut path = parent.below.clone().unwrap();
            path.extend(std::iter::repeat_n(true, k + 1));
            if k + 1 < parts.len() { path.push(false); }
            self.children.push(Child { field: start + field, arity, below: Some(path), ..parent });
        }
    }

    fn nat_child(&mut self, x: E, recursive: bool, varied: u64) {
        let n = self.ctx.len();
        if recursive && self.function.is_some_and(|(h, _)| h.params.len() == n)
            && let Var(index) = self.a.get(x)
        {
            self.children.push(Child {
                parameter: n - 1 - index as usize, field: n, ih: n + 1, varied, arity: 0, below: self.deep.then(Vec::new),
            });
        } else if self.deep {
            self.part_children(x, n, &[(0, 0, 0)]);
        }
    }

    /// Whether this is `()` for a value of `Unit`, which has no other.
    fn only_value(&mut self, pat: s::PatId, ty: E, d: usize) -> Result<bool> {
        Ok(matches!(&self.ast[pat].kind, Pattern::Tuple(ps) if ps.is_empty()) && matches!(self.a.whnf(self.module, ty, d)?, t if matches!(self.a.get(t), Unit(_))))
    }

    /// Refuse a pattern that can't be about a value of this type.
    pub(super) fn fits_type(&mut self, pat: s::PatId, ty: E) -> Result<()> {
        let family = if let Global(id, _) = self.a.head_of(ty) { self.module.families.get(&id).map(|f| (id, f)) } else { None };
        let list = |f: &Family| f.named_constructor("Nil").is_some() && f.named_constructor("Cons").is_some();
        if !family.is_some_and(|(_, f)| list(f)) && self.ast.syntax.iter().any(|note| matches!(note, s::Surface::ListPattern(id, _) if *id == pat)) {
            let ty = self.format_local(ty, self.ctx.len());
            return Err(tactics::err(format!("`[…]` takes a list apart, and this is a `{ty}`")).at(self.ast[pat].span))
        }
        match &self.ast[pat].kind {
            Pattern::Path(path, _) if let [owner @ .., name] = path.as_slice() && !owner.is_empty() => {
                let owner = owner.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
                let of = family.filter(|&(id, _)| self.module.denotes(&owner, id));
                if of.is_none_or(|(_, f)| f.named_constructor(self.ast[name.kind]).is_none()) {
                    let ty = self.format_local(ty, self.ctx.len());
                    return Err(tactics::err(format!("`{owner}::{}` isn't a constructor of `{ty}`", self.ast[name.kind])).at(self.ast[pat].span))
                }
            }
            // With arguments it can't be a variable.
            Pattern::Path(path, Some(_)) if let [name] = path.as_slice() && let Some((_, family)) = family
                // The arms may be of any type that is defined together with this one.
                && !(family.first..family.first + family.members).any(|id| self.module.families[&id].named_constructor(self.ast[name.kind]).is_some())
                && !self.names_structure(pat, ty) => {
                let own: Vec<_> = family.ctors.iter().map(|c| if c.name == "mk" { format!("`{}::mk`", family.owner) } else { format!("`{}`", c.name) }).collect();
                let own = if own.is_empty() { String::new() } else { format!(". It has {}", own.join(", ")) };
                let ty = self.format_local(ty, self.ctx.len());
                return Err(tactics::err(format!("`{}` isn't a constructor of `{ty}`{own}", self.ast[name.kind])).at(self.ast[pat].span))
            }
            Pattern::Tuple(_) if !matches!(self.a.get(ty), Sigma(..)) && family.is_none_or(|(_, f)| f.ctors.len() != 1) => {
                let ty = self.format_local(ty, self.ctx.len());
                return Err(tactics::err(format!("this pattern takes a type with one constructor apart, and `{ty}` isn't one")).at(self.ast[pat].span))
            }
            _ => {}
        }
        Ok(())
    }

    /// How many constructors a type has.
    pub(super) fn constructors(&self, ty: E) -> Option<usize> {
        match (self.a.get(ty), self.a.head_of(ty)) {
            (Nat, _) => Some(2),
            (Sigma(..), _) => Some(1),
            (_, Global(id, _)) => self.module.families.get(&id).map(|f| f.ctors.len()),
            _ => None,
        }
    }

    /// The constructor that built a value, the names of its fields, and the
    /// fields with their types.
    #[allow(clippy::type_complexity)]
    pub(super) fn built(&mut self, x: E, ty: E) -> Result<Option<(String, Vec<String>, Vec<(E, E)>)>> {
        Ok(match self.a.get(x) {
            Zero => Some(("Zero".into(), vec![], vec![])),
            Succ(k) => Some(("Succ".into(), vec![], vec![(k, ty)])),
            Pair(_, a, b) if let Sigma(first, second) = self.a.get(ty) => {
                let second = self.a.sub(second, a)?;
                Some(("mk".into(), vec![], vec![(a, first), (b, second)]))
            }
            _ => {
                let ((ctor, args), (family, params)) = (self.a.head_args(x), self.a.head_args(ty));
                let (Global(ctor, _), Global(family, ls)) = (ctor, family) else { return Ok(None) };
                let Some(f) = self.module.families.get(&family) else { return Ok(None) };
                if f.co || !f.constructors().contains(&ctor) { return Ok(None) }
                let shape = &f.ctors[(ctor - f.first_ctor) as usize];
                let count = params.len() - f.indices;
                if args.len() != count + shape.fields { return Ok(None) }
                let mut rest = self.a.fields(self.module, ctor, ls, &params[..count])?;
                let mut fields = vec![];
                for &x in &args[count..] {
                    let Pi(dom, cod) = self.a.get(rest) else { return Err("missing field".into()) };
                    fields.push((x, dom));
                    rest = self.a.sub(cod, x)?;
                }
                Some((shape.name.clone(), shape.labels.clone(), fields))
            }
        })
    }

    fn order_rows(&mut self, rows: &[Row], ty: E) -> Result<()> {
        for row in rows {
            if let Some(Test::Tuple(pat, 0)) = row.test { self.order_parts(pat, ty)?; }
        }
        Ok(())
    }

    fn split(
        &mut self, (x, ty): (E, E), mut rows: Vec<Row>, goal: E, annotation: Option<Index>,
        matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<E> {
        self.a.tick(d)?;
        let below = std::mem::take(&mut matrix.below);
        for row in &mut rows {
            if let Some(Test::Path(pat)) = row.test && self.names_structure(pat, ty) { row.test = Some(Test::Tuple(pat, 0)); }
            match row.test {
                Some(Test::Nat(_)) => ensure(self.a.get(ty) == Nat, "numeric pattern requires Nat")?,
                Some(Test::Path(pat) | Test::Tuple(pat, _)) => self.fits_type(pat, ty)?,
                _ => {}
            }
        }
        let rows = Rows::new(self.ast, rows);
        if self.a.get(ty) == Nat {
            // Every specialization of a constant Nat motive is Nat, even
            // under the step binders. Share the closed lambda across splits.
            let constant = annotation.is_none() && self.a.get(goal) == Nat;
            let motive = if constant {
                if let Some(m) = matrix.nat_motive { m } else {
                    let m = self.a.put(Lam(ty, goal))?;
                    matrix.nat_motive = Some(m);
                    m
                }
            } else if let Some(i) = annotation {
                let level = self.carrier_level(goal, d)?;
                let sort = self.a.put(Sort(level))?;
                let pi = self.a.put(Pi(ty, sort))?;
                self.check(i, pi, d)?
            } else {
                let body = if matrix.inferred == Some(goal) {
                    self.a.shift(goal, 1)?
                } else {
                    self.a.abstract_vars(goal, &[x])?
                };
                self.a.put(Lam(ty, body))?
            };
            let (base_ty, ih, expected) = if constant {
                (goal, goal, goal)
            } else {
                let result = self.a.put(App(motive, x))?;
                self.equate(result, goal)?;
                let zero = self.a.put(Zero)?;
                let base = self.a.put(App(motive, zero))?;
                let k = self.a.put(Var(0))?;
                let lifted = self.a.shift(motive, 1)?;
                let ih = self.a.put(App(lifted, k))?;
                let k = self.a.put(Var(1))?;
                let succ = self.a.put(Succ(k))?;
                let lifted = self.a.shift(motive, 2)?;
                (base, ih, self.a.put(App(lifted, succ))?)
            };
            let zero = self.a.put(Zero)?;
            let zero = self.refined(x, self.ctx.len(), zero, None);
            let base = self.collected(&rows, Case { name: "Zero", labels: &[], fields: 0, ih: 0, origin: None }, zero, base_ty, below, matrix, d + 1)?;
            let saved = self.children.len();
            self.nat_child(x, matrix.recursive && annotation.is_none(), matrix.varied);
            let k = self.a.put(Var(1))?;
            let succ = self.a.put(Succ(k))?;
            let succ = self.refined(x, self.ctx.len(), succ, None);
            self.ctx.push((None, ty));
            self.ctx.push((None, ih));
            let step = self.collected(&rows, Case { name: "Succ", labels: &[], fields: 1, ih: 1, origin: None }, succ, expected, below, matrix, d + 1)?;
            self.children.truncate(saved);
            self.ctx.truncate(self.ctx.len() - 2);
            let step = self.a.bind_arm(&[(None, ty), (None, ih)], self.ctx.len(), step)?;
            return self.a.put(ElimNat(motive, base, step, x));
        }
        // The built-in pair. The variables of a loop are one.
        if let (Sigma(first, second), None) = (self.a.get(ty), annotation) {
            let body = if matrix.inferred == Some(goal) { self.a.shift(goal, 1)? } else { self.a.abstract_vars(goal, &[x])? };
            let motive = self.a.put(Lam(ty, body))?;
            let result = self.a.put(App(motive, x))?;
            self.equate(result, goal)?;
            let start = self.ctx.len();
            self.ctx.push((None, first));
            let (second, v) = (self.a.shift(second, 1)?, self.a.put(Var(0))?);
            let second = self.a.supply(self.module, second, v)?;
            self.ctx.push((None, second));
            let (whole, u) = (self.a.shift(ty, 2)?, self.a.put(Var(1))?);
            let value = self.a.put(Pair(whole, u, v))?;
            let lifted = self.a.shift(motive, 2)?;
            let expected = self.a.put(App(lifted, value))?;
            let refined = self.refined(x, start, value, None);
            let minor = self.collected(&rows, Case { name: "mk", labels: &[], fields: 2, ih: 0, origin: None }, refined, expected, below, matrix, d + 1)?;
            let minor = self.a.bind_arm(&self.ctx[start..], start, minor)?;
            self.ctx.truncate(start);
            let (fst, snd) = (self.a.put(Fst(x))?, self.a.put(Snd(x))?);
            return self.a.apply(minor, &[fst, snd])
        }
        // `match h {}`, where `h` is a contradiction.
        if rows.rows.is_empty() && matches!(self.a.get(ty), Empty(_)) {
            let body = self.a.shift(goal, 1)?;
            let motive = self.a.put(Lam(ty, body))?;
            return self.a.put(ElimEmpty(motive, x))
        }
        let (Global(id, ls), args) = self.a.head_args(ty) else {
            return Err("expected inductive".into());
        };
        let family = self.module.families.get(&id).ok_or("unknown family")?;
        ensure(!family.co && args.len() >= family.indices, "expected inductive")?;
        let (params, indices) = args.split_at(args.len() - family.indices);
        let level = self.carrier_level(goal, d)?;
        let mut r = if family.eta {
            None
        } else {
            let rec = self.a.levels.rec(family.rec, ls, level)?;
            let rec = self.a.put(rec)?;
            Some(self.a.apply(rec, params)?)
        };
        let members = family.first..family.first + family.members;
        let annotations = match &annotation {
            Some(i) => match &self.ast[*i].kind {
                X::Tuple(ms) if ms.len() == family.members as usize => ms.as_slice(),
                _ if family.members == 1 => std::slice::from_ref(i),
                _ => return Err("expected one motive per member".into()),
            },
            None => &[],
        };
        // The variable can keep its name if nothing here depends on it or on
        // its indices. Then it also keeps the type that it was declared with.
        let mut follows = family.indices == 0 || annotation.is_some();
        for &e in indices.iter().chain([&x]) {
            if let Var(i) = self.a.get(e) { follows |= self.a.depends_on(goal, i, d)?; }
        }
        if annotation.is_none() && family.members == 1 && indices.len() == 1 && !below
            && matrix.inferred != Some(goal)
            && let Some(case @ KnownIndex::Case { .. }) = self.known_index(indices[0], d)?
            && let Some(value) = self.split_case((x, ty), case, &rows, goal, matrix, d)?
        {
            return Ok(value)
        }
        let mut targets = indices.to_vec();
        targets.push(x);
        let mut impossible = vec![false; family.ctors.len()];
        let split = if annotation.is_none() && family.members == 1 && indices.len() == 1
            && let Some(case) = self.known_index(indices[0], d)?
        {
            for (j, skip) in impossible.iter_mut().enumerate() {
                let ctor = family.first_ctor + j as u32;
                let mut t = self.a.fields(self.module, ctor, ls, params)?;
                while let Pi(_, cod) = self.a.get(t) { t = cod }
                let App(_, index) = self.a.get(t) else { return Err("missing index".into()) };
                *skip = self.known_index(index, d)?.is_some_and(|other| case.clashes(other));
            }
            impossible.contains(&true).then_some(case)
        } else { None };
        let alone = family.members > 1 && annotation.is_none() && !self.folds_all(&rows, matrix.arms, id, ty)?;
        let mut motives = vec![];
        for (j, member) in members.clone().enumerate() {
            let count = self.module.families[&member].indices;
            let mut domains = self.a.index_domains(self.module, member, ls, params, count)?;
            let f = self.a.put(Global(member, ls))?;
            let target = self.a.apply(f, params)?;
            let mut target = self.a.shift(target, count as u32)?;
            for i in (0..count as u32).rev() {
                let v = self.a.put(Var(i))?;
                target = self.a.put(App(target, v))?;
            }
            domains.push((None, target));
            let motive = if let Some(&i) = annotations.get(j) {
                let mut ty = self.a.put(Sort(level))?;
                for &(_, dom) in domains.iter().rev() {
                    ty = self.a.put(Pi(dom, ty))?;
                }
                self.check(i, ty, d)?
            } else {
                let body = if let Some(case) = split {
                    self.index_goal(case, goal, level)?
                } else if member == id && matrix.inferred != Some(goal) {
                    self.a.abstract_vars(goal, &targets)?
                } else if alone && member != id {
                    self.a.put(Unit(level))?
                } else {
                    self.a.shift(goal, count as u32 + 1)?
                };
                self.a.bind(&domains, body)?
            };
            if member == id {
                let result = self.a.apply(motive, &targets)?;
                self.equate(result, goal)?;
            }
            motives.push(motive);
            if let Some(head) = r { r = Some(self.a.put(App(head, motive))?); }
        }
        for (j, member) in members.enumerate() {
            let f = &self.module.families[&member];
            for (k, shape) in f.ctors.iter().enumerate() {
                let ctor = f.first_ctor + k as u32;
                let (n, ih) = (shape.fields, shape.children.len());
                let start = self.ctx.len();
                let t = self.a.fields(self.module, ctor, ls, params)?;
                let t = self.push_fields(t, n)?;
                self.push_children(&shape.children, start, &motives, params.len())?;
                // A top-level split of a parameter makes each
                // direct recursive field available via its checked IH.
                let saved = self.children.len();
                if matrix.recursive && self.function.is_some_and(|(h, _)| h.params.len() == start)
                    && let Var(index) = self.a.get(x) && (family.members == 1 || alone && member == id)
                    && annotation.is_none() && family.indices == 0 && !family.co
                {
                    let parameter = start - 1 - index as usize;
                    for (index, &(pos, _, arity)) in shape.children.iter().enumerate().filter(|(_, c)| family.first + c.1 as u32 == id) {
                        self.children.push(Child {
                            parameter, varied: matrix.varied, field: start + pos, ih: start + n + index, arity,
                            below: self.deep.then(Vec::new),
                        });
                    }
                } else if self.deep && family.members == 1 && family.indices == 0 {
                    self.part_children(x, start, &shape.children);
                }
                let mut value = self.a.put(Global(ctor, ls))?;
                value = self.a.apply(value, params)?;
                value = self.a.shift(value, (n + ih) as u32)?;
                for i in (ih..ih+n).rev() {
                    let field = self.a.put(Var(i as u32))?;
                    value = self.a.put(App(value, field))?;
                }
                let result = self.a.shift(t, ih as u32)?;
                let refined = (member == id && follows).then(|| self.refined(x, start, value, (family.indices != 0).then_some(result))).flatten();
                let minor = if split.is_some() && impossible[k] || alone && member != id {
                    self.a.put(Triv(level))?
                } else if let Some(case) = split
                    && let App(_, index) = self.a.get(t)
                    && self.known_index(index, d)?.is_none()
                {
                    // An unknown index may take either shape. Type-check
                    // the reachable arm, then guard its value by the same
                    // elimination as the motive.
                    let lift = (n + ih) as u32;
                    let expected = self.a.shift(goal, lift)?;
                    let value = self.branch(&rows, Case { name: &shape.name, labels: &shape.labels, fields: n, ih, origin: Some((member, ctor)) }, refined, expected, matrix, d + 1)?;
                    let index = self.a.shift(index, ih as u32)?;
                    self.guard_minor(case, goal, level, lift, index, value)?
                } else {
                    let expected = self.specialize(motives[j], start, result, params.len(), value)?;
                    self.collected(&rows, Case { name: &shape.name, labels: &shape.labels, fields: n, ih, origin: Some((member, ctor)) }, refined, expected, below, matrix, d + 1)?
                };
                self.children.truncate(saved);
                let minor = self.a.bind_arm(&self.ctx[start..], start, minor)?;
                self.ctx.truncate(start);
                let Some(head) = r else {
                    // The motive at the rebuilt constructor converts by eta.
                    let mut result = minor;
                    for field in 0..n {
                        let proj = self.a.put(Global(id + 2 + field as u32, ls))?;
                        let proj = self.a.apply(proj, params)?;
                        let value = self.a.put(App(proj, x))?;
                        result = self.a.put(App(result, value))?;
                    }
                    return Ok(result);
                };
                r = Some(self.a.put(App(head, minor))?);
            }
        }
        let r = self.a.apply(r.ok_or("missing constructor")?, indices)?;
        self.a.put(App(r, x))
    }

    /// Whether these arms are one recursion over all types that are defined
    /// together with this one. Then an arm uses a hypothesis, and the others
    /// need arms too. Any other `match` has the arms of its own type alone.
    fn folds_all(&mut self, rows: &Rows<'_>, arms: &[s::Node<s::Arm>], id: u32, ty: E) -> Result<bool> {
        let own = &self.module.families[&id];
        let mut other = None;
        for row in &rows.rows {
            if arms[row.arm].kind.ih.is_some() { return Ok(true) }
            let Some(Test::Path(pat)) = row.test else { continue };
            let Pattern::Path(path, ps) = &self.ast[pat].kind else { continue };
            let name = self.ast[path.last().unwrap().kind];
            let shape = own.block().find_map(|id| self.module.families[&id].ctors.iter().find(|c| c.name == name));
            if let (Some(shape), Some(ps)) = (shape, ps) && ps.len() > shape.fields { return Ok(true) }
            if own.named_constructor(name).is_none() { other = Some((pat, name)); }
        }
        let Some((pat, name)) = other else { return Ok(false) };
        let own: Vec<_> = own.ctors.iter().map(|c| format!("`{}`", c.name)).collect();
        let ty = self.format_local(ty, self.ctx.len());
        Err(tactics::err(format!("`{name}` isn't a constructor of `{ty}`. It has {}. The types that are defined together with it need arms only if one uses a hypothesis (`with`)",
            own.join(", "))).at(self.ast[pat].span))
    }

    pub(super) fn push_fields(&mut self, mut t: E, count: usize) -> Result<E> {
        for _ in 0..count {
            let Pi(dom, cod) = self.a.get(t) else { return Err("missing field".into()) };
            self.ctx.push((None, dom));
            t = cod;
        }
        Ok(t)
    }

    // The induction hypotheses of a constructor with its fields at `start`.
    pub(super) fn push_children(
        &mut self, children: &[(usize, u16, usize)], start: usize, motives: &[E], params: usize,
    ) -> Result<()> {
        for &(pos, child, arity) in children {
            let offset = (self.ctx.len() - start - pos) as u32;
            let mut dom = self.a.shift(self.ctx[start + pos].1, offset)?;
            let mut v = self.a.put(Var(offset - 1 + arity as u32))?;
            for i in (0..arity).rev() {
                let Pi(a, b) = self.a.get(dom) else { return Err("missing child domain".into()) };
                self.ctx.push((None, a));
                dom = b;
                let x = self.a.put(Var(i as u32))?;
                v = self.a.put(App(v, x))?;
            }
            let mut ty = self.specialize(motives[child as usize], start, dom, params, v)?;
            for _ in 0..arity {
                ty = self.a.put(Pi(self.ctx.pop().unwrap().1, ty))?;
            }
            self.ctx.push((None, ty));
        }
        Ok(())
    }

    // Split a value whose index is one constructor `k` of an enumeration. The
    // motive asks for the goal at `k` and for nothing elsewhere, so the goal
    // can speak about the value at its own type. A constructor that takes its
    // index as a field is split on that field too: in the arm, the field is
    // `k`. `None` leaves an index of any other form to the general split.
    fn split_case(
        &mut self, (x, ty): (E, E), case: KnownIndex, rows: &Rows<'_>, goal: E,
        matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<Option<E>> {
        let KnownIndex::Case { family: cases, ls: case_ls, k } = case else { return Ok(None) };
        let (Global(id, ls), args) = self.a.head_args(ty) else { return Ok(None) };
        let module = self.module;
        let family = &module.families[&id];
        let (&index, params) = args.split_last().ok_or("missing index")?;
        // How each constructor gives its index.
        enum Place { Here, Elsewhere, Field(usize) }
        let mut places = vec![];
        for (j, shape) in family.ctors.iter().enumerate() {
            let mut t = self.a.fields(module, family.first_ctor + j as u32, ls, params)?;
            while let Pi(_, cod) = self.a.get(t) { t = cod }
            let App(_, index) = self.a.get(t) else { return Err("missing index".into()) };
            places.push(match self.a.get(index) {
                Var(i) if (i as usize) < shape.fields => Place::Field(shape.fields - 1 - i as usize),
                _ => match self.known_index(index, d)? {
                    Some(other) if case.clashes(other) => Place::Elsewhere,
                    Some(_) => Place::Here,
                    None => return Ok(None),
                }
            });
        }
        let level = self.carrier_level(goal, d)?;
        let sort = self.a.put(Sort(level))?;
        let unit = self.a.put(Unit(level))?;
        let triv = self.a.put(Triv(level))?;
        let enumeration = self.a.put(Global(cases, case_ls))?;
        let count = module.families[&cases].ctors.len();
        let constructor = module.families[&cases].first_ctor;
        let head = self.a.put(Global(id, ls))?;
        let head = self.a.apply(head, params)?;
        // λ i y. (match i { k => λ y. goal, _ => λ _. Unit })(y)
        let motive = {
            let at = |s: &mut Self, i: E, lift: u32| { let h = s.a.shift(head, lift)?; s.a.put(App(h, i)) };
            let var = self.a.put(Var(0))?;
            let here = at(self, var, 1)?;
            let to_sort = self.a.put(Pi(here, sort))?;
            let up = self.carrier_level_in(enumeration, to_sort, d)?;
            let to_sort = self.a.put(Lam(enumeration, to_sort))?;
            let rec = self.a.levels.rec(module.families[&cases].rec, case_ls, up)?;
            let mut all = self.a.put(rec)?;
            let shifted = self.a.shift(to_sort, 2)?;
            all = self.a.put(App(all, shifted))?;
            for c in 0..count {
                let c_value = self.a.put(Global(constructor + c as u32, case_ls))?;
                let dom = at(self, c_value, 0)?;
                let body = if c == k { self.a.abstract_vars(goal, &[x])? } else { unit };
                let f = self.a.put(Lam(dom, body))?;
                let f = self.a.shift(f, 2)?;
                all = self.a.put(App(all, f))?;
            }
            let (i, y) = (self.a.put(Var(1))?, self.a.put(Var(0))?);
            let all = self.a.apply(all, &[i, y])?;
            let dom = at(self, var, 1)?;
            let body = self.a.put(Lam(dom, all))?;
            self.a.put(Lam(enumeration, body))?
        };
        let rec = self.a.levels.rec(family.rec, ls, level)?;
        let mut r = self.a.put(rec)?;
        r = self.a.apply(r, params)?;
        r = self.a.put(App(r, motive))?;
        for (j, (shape, place)) in family.ctors.iter().zip(places).enumerate() {
            let ctor = family.first_ctor + j as u32;
            let (n, ih) = (shape.fields, shape.children.len());
            let start = self.ctx.len();
            let fields = self.a.fields(module, ctor, ls, params)?;
            // The constructor in the context of all fields and hypotheses.
            let built = |s: &mut Self, known: Option<(usize, E)>| -> Result<E> {
                let mut value = s.a.put(Global(ctor, ls))?;
                value = s.a.apply(value, params)?;
                value = s.a.shift(value, (n + ih) as u32)?;
                for i in 0..n {
                    let field = match known {
                        Some((f, e)) if f == i => e,
                        _ => s.a.put(Var((n + ih - 1 - i) as u32))?,
                    };
                    value = s.a.put(App(value, field))?;
                }
                Ok(value)
            };
            let arm = |s: &mut Self, value: E, result: E, known: Option<Refined>, matrix: &mut Matrix<'_>| -> Result<E> {
                let result = s.a.shift(result, ih as u32)?;
                let refined = s.refined(x, start, value, Some(result));
                let expected = s.a.abstract_vars(goal, &[x])?;
                let expected = s.a.put(Lam(ty, expected))?;
                let expected = s.a.shift(expected, (n + ih) as u32)?;
                let Lam(_, expected) = s.a.get(expected) else { unreachable!() };
                let expected = s.a.sub(expected, value)?;
                let before = s.splits.len();
                s.splits.extend(known.map(|known| Split { refined: Some(known), depth: start + n + ih, moved: vec![] }));
                let body = s.branch(rows, Case { name: &shape.name, labels: &shape.labels, fields: n, ih, origin: Some((id, family.first_ctor + j as u32)) }, refined, expected, matrix, d + 1)?;
                s.splits.truncate(before);
                Ok(body)
            };
            let minor = match place {
                Place::Here | Place::Elsewhere => {
                    let result = self.push_fields(fields, n)?;
                    self.push_children(&shape.children, start, &[motive], params.len())?;
                    let body = if matches!(place, Place::Here) {
                        let value = built(self, None)?;
                        arm(self, value, result, None, matrix)?
                    } else { triv };
                    self.a.bind(&self.ctx[start..], body)?
                }
                Place::Field(f) => {
                    let rest = self.push_fields(fields, f + 1)?;
                    let after = self.ctx.len();
                    // What the minor gives once the index is at hand.
                    let result = self.push_fields(rest, n - f - 1)?;
                    self.push_children(&shape.children, start, &[motive], params.len())?;
                    let value = built(self, None)?;
                    let result = self.a.shift(result, ih as u32)?;
                    let mut whole = self.specialize(motive, start, result, params.len(), value)?;
                    for &(_, dom) in self.ctx[after..].iter().rev() { whole = self.a.put(Pi(dom, whole))?; }
                    self.ctx.truncate(after);
                    let up = self.carrier_level(whole, d)?;
                    let var = self.a.put(Var(0))?;
                    let family_goal = self.a.abstract_vars(whole, &[var])?;
                    let family_goal = self.a.put(Lam(enumeration, family_goal))?;
                    let rec = self.a.levels.rec(module.families[&cases].rec, case_ls, up)?;
                    let mut all = self.a.put(rec)?;
                    all = self.a.put(App(all, family_goal))?;
                    for c in 0..count {
                        let known = self.a.put(Global(constructor + c as u32, case_ls))?;
                        let rest = self.a.sub(rest, known)?;
                        let rest = self.a.shift(rest, 1)?;
                        let result = self.push_fields(rest, n - f - 1)?;
                        self.push_children(&shape.children, start, &[motive], params.len())?;
                        let body = if c == k {
                            let value = built(self, Some((f, known)))?;
                            let field = Refined { pos: start + f, value: known, ty: None };
                            arm(self, value, result, Some(field), matrix)?
                        } else { triv };
                        let body = self.a.bind(&self.ctx[after..], body)?;
                        self.ctx.truncate(after);
                        all = self.a.put(App(all, body))?;
                    }
                    let all = self.a.put(App(all, var))?;
                    self.a.bind(&self.ctx[start..], all)?
                }
            };
            self.ctx.truncate(start);
            r = self.a.put(App(r, minor))?;
        }
        let r = self.a.put(App(r, index))?;
        Ok(Some(self.a.put(App(r, x))?))
    }

    // The level of `ty` below a binder of type `dom`.
    fn carrier_level_in(&mut self, dom: E, ty: E, d: usize) -> Result<u32> {
        self.ctx.push((None, dom));
        let level = self.carrier_level(ty, d);
        self.ctx.pop();
        level
    }

    // `value` stands for the variable `x` of a context of `depth`.
    fn refined(&self, x: E, depth: usize, value: E, ty: Option<E>) -> Option<Refined> {
        let Var(i) = self.a.get(x) else { return None };
        Some(Refined { pos: depth - 1 - i as usize, value, ty })
    }

    // Which of the splits from `first` on put a constructor at a position.
    pub(super) fn split_at(&self, first: usize, mut pos: usize) -> Option<usize> {
        (first..self.splits.len()).rev().find(|&i| {
            let split = &self.splits[i];
            if let Some(&before) = pos.checked_sub(split.depth).and_then(|j| split.moved.get(j)) { pos = before; }
            split.refined.is_some_and(|r| r.pos == pos)
        })
    }

    // The constructors that the splits from `first` on found, in the present
    // context. A later split may have taken a field of one apart, or have moved
    // something it mentions, so this goes from the last split to the first.
    pub(super) fn standing(&mut self, first: usize) -> Result<Vec<Standing>> {
        let here = self.ctx.len();
        // What the entries at some positions became, and where.
        let (mut new, mut place) = (HashMap::default(), HashMap::<usize, usize>::default());
        let mut found = vec![];
        for split in self.splits[first..].iter().rev() {
            for (j, &pos) in split.moved.iter().enumerate() {
                let copy = split.depth + j;
                let value = match new.get(&copy) { Some(&value) => value, None => self.a.put(Var((here - 1 - copy) as u32))? };
                new.insert(pos, value);
                place.insert(pos, place.get(&copy).copied().unwrap_or(copy));
            }
            let Some(r) = split.refined else { continue };
            let pos = place.get(&r.pos).copied().unwrap_or(r.pos);
            let value = self.a.transport(r.value, split.depth, here, &new)?;
            let ty = match r.ty {
                Some(ty) => self.a.transport(ty, split.depth, here, &new)?,
                None => self.a.shift(self.ctx[pos].1, (here - pos) as u32)?,
            };
            new.insert(r.pos, value);
            found.push(Standing { pos, value, ty });
        }
        found.reverse();
        Ok(found)
    }

    /// The pattern that no arm has. The splits of this match lead to it.
    #[cold]
    fn missing_arm(&mut self, matrix: &Matrix<'_>) -> Result<Box<Error>> {
        let known = self.standing(matrix.first)?;
        let pattern = if matrix.values.is_empty() { known.first().map_or("_".into(), |k| self.a.pattern_of(self.module, k.value)) } else {
            let parts: Vec<_> = matrix.values.iter()
                .map(|&pos| known.iter().find(|k| k.pos == pos).map_or("_".into(), |k| self.a.pattern_of(self.module, k.value))).collect();
            format!("({})", parts.join(", "))
        };
        let mut e: Box<Error> = MISSING.into();
        e.shown = Some(format!("{MISSING} for `{pattern}`").into());
        Ok(e)
    }

    fn specialize(&mut self, motive: E, start: usize, ty: E, params: usize, value: E) -> Result<E> {
        let (_, args) = self.a.head_args(ty);
        let m = self.a.shift(motive, (self.ctx.len() - start) as u32)?;
        let m = self.a.apply(m, args.get(params..).ok_or("missing parameters")?)?;
        self.a.put(App(m, value))
    }

    // Only a known clash rules out a constructor. A field variable or a
    // stuck computation is still a reachable index.
    fn known_index(&mut self, x: E, d: usize) -> Result<Option<KnownIndex>> {
        let x = self.a.whnf(self.module, x, d)?;
        Ok(match self.a.get(x) {
            Zero | Lit(0) => Some(KnownIndex::Zero),
            Succ(k) => Some(KnownIndex::Succ(k)),
            n @ (Lit(_) | Big(_)) => Some(KnownIndex::Succ(self.a.pred(n)?)),
            Global(id, ls) => self.module.built_by(id).and_then(|family| {
                let f = &self.module.families[&family];
                let k = (id - f.first_ctor) as usize;
                (f.params.is_empty() && f.members == 1 && f.indices == 0 && f.ctors[k].fields == 0
                    && f.ctors.iter().all(|c| c.fields == 0)).then_some(KnownIndex::Case { family, ls, k })
            }),
            _ => None,
        })
    }

    // The recursor still needs a checked minor for impossible constructors.
    // Unit at the motive level supplies a trivial impossible case.
    fn index_goal(&mut self, case: KnownIndex, goal: E, level: u32) -> Result<E> {
        if let KnownIndex::Case { family, ls, k } = case {
            let sort = self.a.put(Sort(level))?;
            let unit = self.a.put(Unit(level))?;
            let (goal, index) = (self.a.shift(goal, 2)?, self.a.put(Var(1))?);
            let up = self.a.levels.add(level, 1)?;
            return self.by_case((family, ls, k), sort, up, (goal, unit), index)
        }
        let nat = self.a.put(Nat)?;
        let sort = self.a.put(Sort(level))?;
        let unit = self.a.put(Unit(level))?;
        let (base, step) = if let KnownIndex::Succ(k) = case {
            (unit, self.a.abstract_vars(goal, &[k])?)
        } else {
            (goal, unit)
        };
        let step = self.a.shift(step, 1)?;
        let step = self.a.put(Lam(sort, step))?;
        let step = self.a.put(Lam(nat, step))?;
        let family = self.a.put(Lam(nat, sort))?;
        let base = self.a.shift(base, 2)?;
        let step = self.a.shift(step, 2)?;
        let index = self.a.put(Var(1))?;
        self.a.put(ElimNat(family, base, step, index))
    }

    // Take an enumeration apart: `hit` at constructor `k`, `miss` elsewhere.
    fn by_case(
        &mut self, (family, ls, k): (u32, u32, usize), motive: E, level: u32, (hit, miss): (E, E), index: E,
    ) -> Result<E> {
        let f = &self.module.families[&family];
        let ty = self.a.put(Global(family, ls))?;
        let motive = self.a.put(Lam(ty, motive))?;
        let rec = self.a.levels.rec(f.rec, ls, level)?;
        let rec = self.a.put(rec)?;
        let mut args = vec![motive];
        args.extend((0..f.ctors.len()).map(|j| if j == k { hit } else { miss }));
        args.push(index);
        self.a.apply(rec, &args)
    }

    fn guard_minor(&mut self, case: KnownIndex, goal: E, level: u32, lift: u32, index: E, value: E) -> Result<E> {
        if let KnownIndex::Case { family, ls, k } = case {
            let triv = self.a.put(Triv(level))?;
            // The index is the bound variable of the motive.
            let body = self.index_goal(case, goal, level)?;
            let body = self.a.sub(body, triv)?;
            let ty = self.a.put(Global(family, ls))?;
            let family_goal = self.a.put(Lam(ty, body))?;
            let family_goal = self.a.shift(family_goal, lift)?;
            let Lam(_, body) = self.a.get(family_goal) else { unreachable!() };
            return self.by_case((family, ls, k), body, level, (value, triv), index)
        }
        let nat = self.a.put(Nat)?;
        let triv = self.a.put(Triv(level))?;
        // Remove the unused scrutinee binder, leaving a family on Nat.
        let body = self.index_goal(case, goal, level)?;
        let body = self.a.sub(body, triv)?;
        let family = self.a.put(Lam(nat, body))?;
        let family = self.a.shift(family, lift)?;
        let (base, step) = match case {
            KnownIndex::Zero | KnownIndex::Case { .. } => (value, triv),
            KnownIndex::Succ(k) => {
                let k = self.a.shift(k, lift)?;
                (triv, self.a.abstract_vars(value, &[k])?)
            }
        };
        let k = self.a.put(Var(0))?;
        let under = self.a.shift(family, 1)?;
        let ih = self.a.put(App(under, k))?;
        let step = self.a.shift(step, 1)?;
        let step = self.a.put(Lam(ih, step))?;
        let step = self.a.put(Lam(nat, step))?;
        self.a.put(ElimNat(family, base, step, index))
    }

    fn branch(
        &mut self, rows: &Rows<'_>, ctor: Case<'_>, refined: Option<Refined>,
        goal: E, matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<E> {
        let start = self.ctx.len();
        let pending = std::mem::take(&mut matrix.rebind);
        self.splits.push(Split { refined, depth: start, moved: pending.clone() });
        // The copies below take the place of the bindings they generalize.
        let children = (!pending.is_empty()).then(|| self.children.clone());
        for c in self.children.iter_mut().filter(|_| !pending.is_empty()) {
            let moved = |pos: usize| pending.binary_search(&pos).map_or(pos, |i| start + i);
            (c.field, c.ih) = (moved(c.field), moved(c.ih));
        }
        let mut target = goal;
        let moves = self.moved.len();
        for &pos in &pending {
            if self.facts.contains(&pos) { self.facts.push(self.ctx.len()) }
            self.moved.push((pos, self.ctx.len()));
            let head = self.a.whnf(self.module, target, d)?;
            let Pi(dom, cod) = self.a.get(head) else { return Err("expected dependent field".into()) };
            self.ctx.push((self.ctx[pos].0, dom));
            if self.module.record_info && let Some(sym) = self.ctx[pos].0 {
                self.inherit_ctx_span(pos, self.ctx.len() - 1, sym);
            }
            target = cod;
        }
        matrix.case.push(ctor.name.to_owned());
        let value = self.specialized_branch(rows, ctor, target, matrix, d, &pending)?;
        matrix.case.pop();
        self.moved.truncate(moves);
        self.facts.retain(|&i| i < start);
        matrix.rebind = pending;
        self.splits.pop();
        if let Some(children) = children { *self.children = children; }
        let value = self.a.bind(&self.ctx[start..], value)?;
        self.ctx.truncate(start);
        Ok(value)
    }

    /// Whether this is `P { a, .. }`, where `P` is a type with one constructor,
    /// and the type of the value.
    fn names_structure(&self, pat: s::PatId, ty: E) -> bool {
        let Pattern::Path(path, Some(ps)) = &self.ast[pat].kind else { return false };
        let Global(id, _) = self.a.head_of(ty) else { return false };
        let Some(family) = self.module.families.get(&id) else { return false };
        if family.ctors.len() != 1 || family.named_constructor(self.ast[path.last().unwrap().kind]).is_some() || !self.by_name(ps) { return false }
        let name = path.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
        self.module.denotes(&name, id)
    }

    /// Whether fields are written as `field := pattern` or `..`.
    pub(super) fn by_name(&self, ps: &[s::PatId]) -> bool {
        ps.iter().any(|&p| matches!(self.ast[p].kind, Pattern::Field(..) | Pattern::Rest))
    }

    /// The patterns of a constructor in the order of its fields, where some are
    /// written `field := pattern` or `..`.
    pub(super) fn in_order(&self, (ctor, labels): (&str, &[String]), fields: usize, ps: &[s::PatId]) -> Result<Vec<s::PatId>> {
        self.by_label((ctor, "field", labels), fields, ps)
    }

    /// The same for a constructor's fields or a tuple's parts, whichever `kind` says.
    pub(super) fn by_label(&self, (ctor, kind, labels): (&str, &str, &[String]), fields: usize, ps: &[s::PatId]) -> Result<Vec<s::PatId>> {
        let mut found = vec![None; fields];
        let (mut named, mut rest) = (false, None);
        let ctor = if kind == "part" { "this tuple".to_owned() } else if ctor == "mk" { "this structure".to_owned() } else { format!("`{ctor}`") };
        for (i, &p) in ps.iter().enumerate() {
            let refuse = |message: String| Err(tactics::err(message).at(self.ast[p].span));
            let (at, pat) = match self.ast[p].kind {
                Pattern::Rest if i + 1 == ps.len() => { rest = Some(p); break }
                Pattern::Rest => return refuse(format!("`..` stands for all {kind}s that are left, so it comes last")),
                Pattern::Field(name, pat) => {
                    named = true;
                    let name = self.ast[name.kind];
                    let Some(at) = labels.iter().position(|l| l == name) else {
                        let own: Vec<_> = labels.iter().filter(|l| *l != "_").map(|l| format!("`{l}`")).collect();
                        return refuse(if own.is_empty() { format!("the {kind}s of {ctor} have no names. Write their patterns in order") }
                            else { format!("{ctor} has no {kind} `{name}`. It has {}", own.join(", ")) })
                    };
                    (at, pat)
                }
                _ if named => return refuse("a pattern without a name can't follow one with a name".into()),
                _ => (i, p),
            };
            let Some(place) = found.get_mut(at) else { return refuse(format!("{ctor} has no {kind} left for this pattern")) };
            if place.replace(pat).is_some() { return refuse(format!("`{}` has a pattern already", labels[at])) }
        }
        let missing: Vec<_> = (0..fields).filter(|&i| rest.is_none() && found[i].is_none()).map(|i| format!("`{}`", labels[i])).collect();
        if !missing.is_empty() {
            return Err(tactics::err(format!("this pattern leaves out {}. Write `..` at its end for all other {kind}s", missing.join(", "))))
        }
        Ok(found.into_iter().map(|p| p.or(rest).unwrap()).collect())
    }

    fn specialized_branch(
        &mut self, rows: &Rows<'_>, Case { name, labels, fields, ih, origin }: Case<'_>,
        goal: E, matrix: &mut Matrix<'_>, d: usize, pending: &[usize],
    ) -> Result<E> {
        self.a.tick(d)?;
        let rebound = self.ctx.len() - pending.len();
        let start = rebound - fields - ih;
        let mut selected = vec![];
        for row in rows.of(name) {
            self.a.tick(d)?;
            let mut row = row.clone();
            if !pending.is_empty() {
                for pos in row.columns.iter_mut().map(|c| &mut c.0)
                    .chain(row.bindings.iter_mut().map(|b| &mut b.0))
                {
                    if let Ok(i) = pending.binary_search(pos) { *pos = rebound + i; }
                }
            }
            let (pat, from) = match row.test {
                Some(Test::Path(pat)) => (pat, 0),
                Some(Test::Tuple(pat, from)) => (pat, from),
                Some(Test::Nat(n)) => {
                    if n > 0 { row.columns.insert(0, (start, Test::Nat(n - 1))); }
                    selected.push(row);
                    continue;
                }
                None | Some(Test::Each) => {
                    selected.push(row);
                    continue;
                }
            };
            let mut rest = None;
            let ordered;
            let parts = self.ordered.get(&pat).cloned();
            if self.module.record_info && let Some((family_id, ctor_id)) = origin {
                match &self.ast[pat].kind {
                    Pattern::Path(path, ps) => {
                        if name == "mk" && path.last().map(|n| self.ast[n.kind]) != Some("mk") {
                            self.note_path_global(path, family_id);
                        } else {
                            self.note_path_global(path, ctor_id);
                        }
                        if let Some(ps) = ps && self.module.families.get(&family_id).is_some_and(|f| f.eta) {
                            for &p in ps {
                                if let Pattern::Field(field_name, _) = self.ast[p].kind {
                                    self.note_member(field_name.span, family_id);
                                }
                            }
                        }
                    }
                    Pattern::Tuple(ps) if self.module.families.get(&family_id).is_some_and(|f| f.eta) => {
                        for &p in ps {
                            if let Pattern::Field(field_name, _) = self.ast[p].kind {
                                self.note_member(field_name.span, family_id);
                            }
                        }
                    }
                    _ => {}
                }
            }
            let ps = match &self.ast[pat].kind {
                Pattern::Path(_, Some(ps)) | Pattern::Tuple(ps) if parts.is_none() && self.by_name(ps) => {
                    ordered = self.in_order((name, labels), fields, ps).map_err(|e| e.at(self.ast[pat].span))?;
                    &ordered
                }
                Pattern::Path(_, ps) => ps.as_deref().unwrap_or_default(),
                // In `⟨x, hx, hy⟩` the last field is itself `⟨hx, hy⟩`.
                Pattern::Tuple(ps) => {
                    let ps = &parts.as_deref().unwrap_or(ps)[from..];
                    if fields > 0 && ps.len() > fields {
                        rest = Some((start + fields - 1, Test::Tuple(pat, from + fields - 1)));
                        &ps[..fields - 1]
                    } else {
                        ensure(ps.len() == fields, "pattern arity")?;
                        ps
                    }
                }
                _ => return Err("pattern".into()),
            };
            let arm = &matrix.arms[row.arm].kind;
            let separate = if arm.pat == pat { arm.ih.as_deref() } else { None };
            if let Some(hs) = separate {
                ensure(ps.len() == fields && hs.len() == ih, "IH arity")?;
            } else if rest.is_none() {
                ensure(ps.len() == fields || ps.len() == fields + ih, "pattern arity")?;
            }
            // Finish specializing this field before its dependent suffix.
            let pending_columns = row.columns.len();
            for (i, &p) in ps.iter().chain(separate.unwrap_or_default()).enumerate() {
                self.a.tick(d)?;
                match &self.ast[p].kind {
                    Pattern::Wild | Pattern::Rest => continue,
                    Pattern::Nat(n) if i < fields =>
                        row.columns.push((start + i, Test::Nat(natural(self.ast[*n])?))),
                    Pattern::Path(path, args) if path.len() == 1 => {
                        let name = path[0];
                        let sym = name.kind;
                        if args.is_none() && (i >= fields || (row.columns.is_empty()
                            && !self.field_constructor(self.ctx[start + i].1, self.ast[sym], d)?))
                        {
                            row.bindings.push((start + i, name));
                        } else {
                            ensure(i < fields, "expected IH binder")?;
                            row.columns.push((start + i, Test::Path(p)));
                        }
                    }
                    Pattern::Path(..) if i < fields => row.columns.push((start + i, Test::Path(p))),
                    Pattern::Tuple(_) if i < fields && self.only_value(p, self.ctx[start + i].1, d)? => continue,
                    Pattern::Tuple(_) if i < fields => row.columns.push((start + i, Test::Tuple(p, 0))),
                    _ => return Err("expected binder or constructor".into()),
                }
            }
            row.columns.extend(rest);
            row.columns.rotate_left(pending_columns);
            selected.push(row);
        }
        // Delay classification until earlier tests have specialized
        // the field carrier. Resolve all rows at the chosen column so
        // binders fall through into both branches.
        loop {
            let Some(first) = selected.first() else { return Err(self.missing_arm(matrix)?) };
            let Some(&(pos, _)) = first.columns.first() else { break };
            for row in &mut selected {
                if let Some(i) = row.columns.iter().position(|c| c.0 == pos)
                    && let Test::Path(pat) = row.columns[i].1
                    && let Pattern::Path(path, None) = &self.ast[pat].kind
                    && let [sym] = path.as_slice()
                    && !self.field_constructor(self.ctx[pos].1, self.ast[sym.kind], d)?
                {
                    row.columns.remove(i);
                    row.bindings.push((pos, *sym));
                }
            }
            if selected[0].columns.first().is_some_and(|c| c.0 == pos) { break }
        }
        let first = &selected[0];
        // Keep arithmetic heads intact for the tactic's own reducer.
        let goal = if matches!(self.ast[matrix.arms[first.arm].kind.body].kind, X::By(_)) {
            goal
        } else {
            // A name for a `∀` or a `∧`, as `Deriv(d, f, p)`, says more than what it stands for.
            let written = self.a.beta(goal)?;
            let shape = self.a.whnf(self.module, goal, d)?;
            // Also `(out: A, errors: B)` more than `A × B`.
            let named = self.a.part_names(self.module, written)?.is_some()
                || matches!(self.a.get(shape), Pi(..) | Sigma(..)) && matches!(self.a.head_of(written), Global(id, _) if self.module.names_type(id));
            // And `a <= b` more than a field of what `<=` is defined by.
            if named || matches!(self.a.head_of(shape), Fst(_) | Snd(_)) { written } else { shape }
        };
        // Test only what the first surviving row needs. Rows without
        // a test at this position fall through into every child, in order.
        if let Some(&(pos, _)) = first.columns.first() {
            for row in &mut selected {
                row.test = row.columns.iter().position(|c| c.0 == pos)
                    .map(|i| row.columns.remove(i).1);
            }
            let offset = (self.ctx.len() - pos) as u32;
            let x = self.a.put(Var(offset - 1))?;
            let ty = self.a.shift(self.ctx[pos].1, offset)?;
            self.order_rows(&selected, ty)?;
            let ty = self.a.whnf(self.module, ty, d)?;
            // Move the dependent suffix into the motive. Each minor
            // then receives fields at the refined types, and the result
            // is applied to the original fields in telescope order.
            let end = self.ctx.len();
            for i in pos + 1..end {
                if self.a.depends_on(self.ctx[i].1, (i - pos - 1) as u32, d)? {
                    let mut args = vec![];
                    let mut domains = vec![];
                    for j in i..end {
                        let lift = (end - j) as u32;
                        let dom = self.a.shift(self.ctx[j].1, lift)?;
                        domains.push(self.a.abstract_vars(dom, &args)?);
                        args.push(self.a.put(Var(lift - 1))?);
                    }
                    let mut target = self.a.abstract_vars(goal, &args)?;
                    for dom in domains.into_iter().rev() { target = self.a.put(Pi(dom, target))?; }
                    matrix.rebind = (i..end).collect();
                    let result = self.split((x, ty), selected, target, None, matrix, d)?;
                    matrix.rebind = vec![];
                    return self.a.apply(result, &args);
                }
            }
            return self.split((x, ty), selected, goal, None, matrix, d);
        }
        matrix.used[first.arm] = true;
        let mut names = heather_k1::hash::HashSet::default();
        let lets = self.lets.len();
        let mut aliased = vec![];
        // The generalized parameters have the constructor in their types, and
        // so have the goal and the measure.
        let all = self.measured.is_some() || !matrix.general.is_empty() || matrix.dependent || matrix.equation.is_some();
        let known = if all || first.bindings.iter().any(|b| self.split_at(matrix.first, b.0).is_some()) {
            self.standing(matrix.first)?
        } else { vec![] };
        for &(pos, name_node) in &first.bindings {
            let name = name_node.kind;
            ensure(first.bindings.len() == 1 || names.insert(name), "duplicate binder")?;
            if let Some(&Standing { value, ty, .. }) = known.iter().rev().find(|k| k.pos == pos) {
                let let_id = self.lets.len();
                self.lets.push((Some(name), self.ctx.len(), value, ty));
                if self.module.record_info {
                    self.bind_let_span(let_id, name, name_node.span, true);
                }
                aliased.push(pos);
                continue
            }
            if self.ctx[pos].0.is_none() {
                self.ctx[pos].0 = Some(name);
                if self.module.record_info {
                    self.bind_ctx_span(pos, name, name_node.span);
                }
                continue
            }
            // The value is a variable that keeps its own name as well.
            let lift = (self.ctx.len() - pos) as u32;
            let value = self.a.put(Var(lift - 1))?;
            let ty = self.a.shift(self.ctx[pos].1, lift)?;
            let let_id = self.lets.len();
            self.lets.push((Some(name), self.ctx.len(), value, ty));
            if self.module.record_info {
                self.bind_let_span(let_id, name, name_node.span, true);
            }
            aliased.push(pos);
        }
        if all {
            for &Standing { pos, value, ty } in &known {
                let Some(name) = self.ctx[pos].0 else { continue };
                if first.bindings.iter().any(|b| b.1.kind == name) { continue }
                let let_id = self.lets.len();
                self.lets.push((Some(name), self.ctx.len(), value, ty));
                if self.module.record_info {
                    self.inherit_ctx_to_let(pos, let_id, name);
                }
            }
        }
        // The value is the constructor by now, so its equation is `C = C`.
        if let Some((eq_name, pos)) = matrix.equation && !first.bindings.iter().any(|b| b.1.kind == eq_name.kind) {
            let name = eq_name.kind;
            let (value, ty) = match known.iter().rev().find(|k| k.pos == pos) {
                Some(k) => (k.value, k.ty),
                None => { let lift = (self.ctx.len() - pos) as u32; (self.a.put(Var(lift - 1))?, self.a.shift(self.ctx[pos].1, lift)?) }
            };
            let (proof, says) = (self.a.put(Refl(ty, value))?, self.a.put(Id(ty, value, value))?);
            let let_id = self.lets.len();
            self.lets.push((Some(name), self.ctx.len(), proof, says));
            if self.module.record_info {
                self.bind_let_span(let_id, name, eq_name.span, true);
            }
        }
        let body = matrix.arms[first.arm].kind.body;
        let value = if let Some(known) = &mut matrix.known { known.next().unwrap() } else { self.generalized_arm(body, first, goal, matrix, d)? };
        matrix.leaves.push(value);
        self.lets.truncate(lets);
        for &(pos, name_node) in &first.bindings {
            if aliased.contains(&pos) { continue }
            self.ctx[pos].0 = None;
            if !self.a.parts.iter().any(|p| p.0 == pos) { self.a.parts.push((pos, name_node.kind)); }
        }
        Ok(value)
    }

    /// The value of an arm, as a function of what the match generalizes.
    fn generalized_arm(&mut self, body: Index, first: &Row, goal: E, matrix: &mut Matrix<'_>, d: usize) -> Result<E> {
        let start = self.ctx.len();
        let mut target = goal;
        let moves = self.moved.len();
        let children = (!matrix.general.is_empty()).then(|| self.children.clone());
        for (i, &(_, _, from)) in matrix.general.iter().enumerate() {
            for c in self.children.iter_mut() {
                if c.field == from { c.field = start + i }
                if c.ih == from { c.ih = start + i }
            }
        }
        for &(name, fact, from) in &matrix.general {
            let head = self.a.whnf(self.module,target,d)?;
            let Pi(dom, cod) = self.a.get(head) else { return Err("expected generalized motive".into()) };
            // The generalized parameter is still an outer binding, even
            // though its lambda follows the pattern fields in the minor.
            let shadowed = first.bindings.iter().any(|&(_, n)| Some(n.kind) == name);
            if fact { self.facts.push(self.ctx.len()) }
            self.moved.push((from, self.ctx.len()));
            self.ctx.push((name.filter(|_| !shadowed), dom));
            if self.module.record_info && let Some(sym) = name.filter(|_| !shadowed) {
                self.inherit_ctx_span(from, self.ctx.len() - 1, sym);
            }
            target = cod;
        }
        if matrix.written { target = self.a.beta(target)?; target = self.a.arms_taken(self.module, target, d)?; }
        let others = matches!(self.ast[matrix.arms[first.arm].kind.pat].kind, Pattern::Wild) && !matrix.case.is_empty() && matrix.arms[first.arm].kind.pat != s::PatId::WILD;
        let value = if others {
            matrix.others += 1;
            match self.arm_body(body, target, d) {
                // Go on, to report all cases that fail. The hole is never used.
                Err(e) if !e.is_resource_error() && !e.wants_more() => {
                    matrix.failed.push((matrix.case.join(", "), e));
                    self.a.fresh(self.ctx, target)
                }
                value => value,
            }
        } else { self.arm_body(body, target, d) };
        if let Some(children) = children { *self.children = children; }
        let mut value = value?;
        self.moved.truncate(moves);
        self.facts.retain(|&i| i < start);
        while self.ctx.len() > start {
            let (name, dom) = self.ctx.pop().unwrap();
            value = self.a.binder(Lam(dom, value), name)?;
        }
        Ok(value)
    }

    pub(super) fn corec(
        &mut self,
        path: &[s::Name],
        init: Index,
        fields: &[s::Node<s::Field>],
        goal: E,
        d: usize,
    ) -> Result<E> {
        let goal = self.a.whnf(self.module, goal, d)?;
        let (Global(id, ls), args) = self.a.head_args(goal) else {
            return Err("expected coinductive".into());
        };
        let family = self.module.families.get(&id).ok_or("unknown coinductive")?;
        ensure(
            family.co
                && path.len() == 1
                && self.module.denotes(self.ast[path[0].kind], id)
                && fields.len() == family.projections.len()
                && args.len() >= family.indices,
            "wrong corecursor",
        )?;
        if self.module.record_info {
            self.note_path_global(path, id);
        }
        let (params, indices) = args.split_at(args.len() - family.indices);
        let domains = self
            .a
            .index_domains(self.module, id, ls, params, family.indices)?;
        let (init, state) = self.infer(init, d)?;
        let level = self.carrier_level(state, d)?;
        let state_type = self.a.shift(state, family.indices as u32)?;
        let state = self.a.bind(&domains, state_type)?;
        let rec = self.a.levels.rec(family.rec, ls, level)?;
        let r = self.a.put(rec)?;
        let r = self.a.apply(r, params)?;
        let mut r = self.a.put(App(r, state))?;
        for (pos, name) in family.projections.iter().enumerate() {
            let field = fields
                .iter()
                .find(|f| self.ast[f.kind.name.kind] == name)
                .ok_or("missing observation")?;
            if self.module.record_info {
                self.note_member(field.kind.name.span, id);
            }
            // A plain observation is independent of its target. Its
            // codomain under that binder also works under a state binder.
            let proj = id + 1 + pos as u32;
            let mut result = self.a.fields(self.module, proj, ls, params)?;
            for _ in &domains {
                let Pi(_, rest) = self.a.get(result) else { return Err("index arity".into()) };
                result = rest;
            }
            let Pi(_, cod) = self.a.get(result) else { return Err("observation arity".into()) };
            let cod = if self.module.observations[&proj].1 {
                self.a.shift(state_type, 1)?
            } else { cod };
            let mut expected = self.a.put(Pi(state_type, cod))?;
            for &(_, dom) in domains.iter().rev() {
                expected = self.a.put(Pi(dom, expected))?;
            }
            let step = self.check(field.kind.value, expected, d)?;
            r = self.a.put(App(r, step))?;
        }
        let r = self.a.apply(r, indices)?;
        self.a.put(App(r, init))
    }
    pub(super) fn project(&mut self, x: E, ty: E, name: &str) -> Result<(E, E)> {
        self.a.projection(self.module, x, ty, name)
    }

    /// `⟨a, b, c⟩`, a value of a type with one constructor. What is left over
    /// for the last field builds that field in the same way.
    pub(super) fn anonymous(&mut self, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let ty = self.a.built(self.module, goal, d)?;
        if let Sigma(a, b) = self.a.get(ty) && args.len() > 1 {
            let x = self.check(args[0].kind.value, a, d + 1)?;
            let b = self.a.supply(self.module, b, x)?;
            let y = if args.len() == 2 { self.check(args[1].kind.value, b, d + 1)? } else { self.anonymous(&args[1..], b, d + 1)? };
            return self.a.put(Pair(goal, x, y))
        }
        let (head, params) = self.a.head_args(ty);
        let family = if let Global(id, _) = head { self.module.families.get(&id) } else { None };
        let (Global(_, ls), Some(family)) = (head, family.filter(|f| f.ctors.len() == 1 && f.indices == 0)) else {
            let ty = self.format_local(ty, self.ctx.len());
            return Err(tactics::err(format!("`⟨…⟩` builds a type with one constructor, and `{ty}` isn't one")))
        };
        let (ctor, fields) = (family.first_ctor, family.ctors[0].fields);
        ensure(args.len() == fields || fields > 0 && args.len() > fields, "wrong number of values in `⟨…⟩`")?;
        let mut rest = self.a.fields(self.module, ctor, ls, &params)?;
        let head = self.a.put(Global(ctor, ls))?;
        let mut x = self.a.apply(head, &params)?;
        for i in 0..fields {
            rest = self.a.whnf(self.module, rest, d)?;
            let Pi(dom, cod) = self.a.get(rest) else { return Err("missing field".into()) };
            let field = if i + 1 == fields && args.len() > fields { self.anonymous(&args[i..], dom, d + 1)? }
                else { self.argument(args[i].kind.value, (dom, cod.into()), d + 1)? };
            x = self.a.put(App(x, field))?;
            rest = self.a.supply(self.module, cod, field)?;
        }
        Ok(x)
    }

    /// `Ring { zero: 0, add: plus, … }`, where the expected type says which
    /// `Ring`. Some fields may come from parents: each parent is built from its
    /// own fields, or found if none are given.
    pub(super) fn known_literal(&mut self, h: Index, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<Option<E>> {
        let X::Path(path) = &self.ast[h].kind else { return Ok(None) };
        let name = path.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
        let Some(id) = self.module.lookup(&name) else { return Ok(None) };
        let Some(f) = self.module.families.get(&id).filter(|f| f.eta) else { return Ok(None) };
        let inherits = |a: &s::Node<s::Arg>| a.kind.name.is_some_and(|n| {
            let key = self.ast[n.kind];
            !f.projections.iter().chain(&f.params).any(|p| p == key) && self.module.parent_with(f, key).is_some()
        });
        if args.iter().any(|a| a.kind.name.is_none()) { return Ok(None) }
        let own = |a: &s::Node<s::Arg>| a.kind.name.is_some_and(|n| f.projections.iter().any(|p| p == self.ast[n.kind]));
        if !args.iter().any(inherits) && !(f.class && args.iter().all(own) && self.a.unsolved(goal)? == 0) { return Ok(None) }
        let ty = self.a.whnf(self.module, goal, d)?;
        if !matches!(self.a.head_of(ty), Global(found, _) if found == id) { return Ok(None) }
        if self.module.record_info {
            self.note_path_global(path, id);
        }
        self.fields_of(args, ty, d).map(Some)
    }

    /// A value of a structure from its fields, all of them named.
    pub(super) fn fields_of(&mut self, args: &[s::Node<s::Arg>], ty: E, d: usize) -> Result<E> {
        let mut seen = heather_k1::hash::HashSet::default();
        for n in args.iter().filter_map(|a| a.kind.name) {
            ensure(seen.insert(self.ast[n.kind]), "duplicate field")
                .map_err(|_| tactics::err(format!("duplicate field `{}`", self.ast[n.kind])).at(n.span))?;
        }
        self.fill_fields(&args.iter().collect::<Vec<_>>(), ty, d)
    }

    fn fill_fields(&mut self, args: &[&s::Node<s::Arg>], ty: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        let (Global(id, ls), mut values) = self.a.head_args(ty) else { return Err("expected struct".into()) };
        let f = self.module.families.get(&id).ok_or("unknown struct")?;
        let ctor = f.constructor()?;
        let mut own: Vec<Option<Index>> = vec![None; f.projections.len()];
        let mut inherited: Vec<Vec<&s::Node<s::Arg>>> = vec![vec![]; f.parents.len()];
        for &arg in args {
            let name = arg.kind.name.ok_or("expected a field name")?;
            let key = self.ast[name.kind];
            if let Some(i) = f.projections.iter().position(|p| p == key) {
                if self.module.record_info {
                    self.note_member(name.span, id);
                }
                own[i] = Some(arg.kind.value);
            } else if let Some(i) = self.module.parent_with(f, key) {
                inherited[i].push(arg);
            } else {
                return Err(tactics::err(format!("unknown field `{key}`")).at(name.span));
            }
        }
        let mut rest = self.a.fields(self.module, ctor, ls, &values)?;
        for (i, field) in f.projections.iter().enumerate() {
            rest = self.a.whnf(self.module, rest, d)?;
            let Pi(dom, cod) = self.a.get(rest) else { return Err("missing field".into()) };
            let parts = inherited.get(i).map_or(&[][..], Vec::as_slice);
            let default = self.module.defaults.get(&ctor).and_then(|ps| ps.get(f.params.len() + i)).and_then(|p| p.value);
            let value = if let Some(value) = own[i] {
                if let Some(name) = parts.first().and_then(|a| a.kind.name) {
                    return Err(tactics::err(format!("`{}` is part of `{field}`", self.ast[name.kind])).at(name.span));
                }
                self.argument(value, (dom, cod.into()), d + 1)?
            } else if !parts.is_empty() {
                self.fill_fields(parts, dom, d + 1)?
            } else if f.class && i < f.parents.len() {
                self.defer(dom)?
            } else if let Some(default) = default {
                let default = self.a.import(self.module, default, ls, d)?;
                self.a.default_after(default, &values)?
            } else {
                return Err(tactics::err(format!("missing required field `{field}`")));
            };
            values.push(value);
            rest = self.a.supply(self.module, cod, value)?;
        }
        let head = self.a.put(Global(ctor, ls))?;
        self.a.apply(head, &values)
    }
}

impl Module {
    /// Which parent field leads to an inherited field, taking the shortest path first.
    pub(super) fn parent_with(&self, f: &Family, key: &str) -> Option<usize> {
        let mut queue: std::collections::VecDeque<_> = f.parents.iter().copied().enumerate().collect();
        let mut seen = heather_k1::hash::HashSet::default();
        while let Some((first, id)) = queue.pop_front() {
            if !seen.insert(id) { continue }
            let f = &self.families[&id];
            if f.projections.iter().any(|s| s == key) { return Some(first) }
            queue.extend(f.parents.iter().map(|&p| (first, p)));
        }
        None
    }
}

impl Elab<'_, '_> {
    /// Refuse a parent that brings a class which an earlier one brings too. The
    /// new class would have two of it, say two unrelated `≈`.
    fn one_of_each(&mut self, first: usize) -> Result<()> {
        let last = self.ctx.len() - 1;
        if first == last { return Ok(()) }
        let parts = |el: &Self, i: usize| {
            let Global(id, _) = el.a.head_args(el.ctx[i].1).0 else { return (0, vec![]) };
            let (mut parts, mut at) = (vec![id], 0);
            while let Some(f) = parts.get(at).map(|id| &el.module.families[id]) {
                for &part in &f.parents { if !parts.contains(&part) { parts.push(part); } }
                at += 1;
            }
            (id, parts)
        };
        let (new, brought) = parts(self, last);
        for i in first..last {
            let (old, given) = parts(self, i);
            for &part in brought.iter().filter(|part| given.contains(part)) {
                // The same class about another relation is a different thing.
                let mut found = vec![];
                for (i, whole) in [(i, old), (last, new)] {
                    let x = self.a.put(Var((last - i) as u32))?;
                    let ty = self.a.shift(self.ctx[i].1, (last - i + 1) as u32)?;
                    if whole == part { found.push(ty); }
                    else if let Some((_, ty)) = self.a.inherited(self.module, x, ty, |id, _| id == part)? { found.push(ty); }
                }
                let [a, b] = found[..] else { continue };
                match self.a.attempt(self.module, a, b, false) {
                    Ok(()) => {}
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(_) => continue,
                }
                let name = |id: u32| self.module.families[&id].owner.as_str();
                let advice = if part == new { String::new() } else { format!(". `{0}` can need one instead: `class {0}<A: {1}>`", name(new), name(part)) };
                return Err(tactics::err(format!("`{}` and `{}` each bring their own `{}`{advice}", name(old), name(new), name(part))))
            }
        }
        Ok(())
    }
}

impl Arena {
    // Parents precede their children in the checked prefix. Visit each
    // inherited dictionary at most once, taking the shortest path first.
    pub(super) fn inherited(&mut self, module: &Module, x: E, ty: E,
        matches: impl Fn(u32, &Family) -> bool) -> Result<Option<(E, E)>> {
        let mut queue = std::collections::VecDeque::from([(x, ty)]);
        let mut seen = heather_k1::hash::HashSet::default();
        while let Some((x, ty)) = queue.pop_front() {
            let Global(id, _) = self.head_of(ty) else { continue };
            let Some(f) = module.families.get(&id) else { continue };
            for (parent, field) in f.parents.iter().zip(&f.projections) {
                self.tick(0)?;
                if !seen.insert(*parent) { continue }
                let pair = self.projection(module, x, ty, field)?;
                if matches(*parent, &module.families[parent]) { return Ok(Some(pair)) }
                queue.push_back(pair);
            }
        }
        Ok(None)
    }

    pub(super) fn projection(&mut self, module: &Module, x: E, ty: E, name: &str) -> Result<(E, E)> {
        let (Global(id, ls), args) = self.head_args(ty) else {
            return Err("expected struct".into());
        };
        let family = module.families.get(&id).ok_or("unknown struct")?;
        let pos = family
            .projections
            .iter()
            .position(|f| f == name)
            .ok_or("unknown field")?;
        let proj = id + if family.co { 1 } else { 2 } + pos as u32;
        let t = self.fields(module, proj, ls, &args)?;
        let Pi(_, cod) = self.get(t) else { return Err("projection arity".into()) };
        let p = self.put(Global(proj, ls))?;
        let p = self.apply(p, &args)?;
        Ok((self.put(App(p, x))?, self.sub(cod, x)?))
    }
}

impl Family {
    /// The constructor for `true` or `false`, of a family known to be a `Bool`.
    pub(super) fn two_valued(&self, yes: bool) -> u32 {
        let first = ["true", "True"].contains(&&*self.ctors[0].name);
        self.first_ctor + u32::from(first != yes)
    }
}

pub(super) struct StateShape {
    /// Whether `false`, `Nil` or `None` is declared first.
    pub base_first: bool,
    pub element: Option<E>,
    pub option: bool,
}

impl Elab<'_, '_> {
    // Validate the whole shape before using a user-defined family as a fold.
    pub(super) fn state_shape(&mut self, ty: E, sequence: bool) -> Result<StateShape> {
        let (head, args) = self.a.head_args(ty);
        let Global(id, ls) = head else { return Err("expected List, Option or Bool".into()) };
        let f = self.module.families.get(&id).ok_or("expected inductive")?;
        let name = f.owner.rsplit("::").next().unwrap();
        let option = sequence && name == "Option";
        let (family, base, step, error) = if option {
            ("Option", "None", "Some", "expected Option with None and Some")
        } else if sequence {
            ("List", "Nil", "Cons", "expected List with Nil and Cons")
        } else if f.named_constructor("false").is_some() {
            ("Bool", "false", "true", "expected Bool with false and true")
        } else {
            ("Bool", "False", "True", "expected Bool with False and True")
        };
        ensure(name == family && f.members == 1 && !f.co && f.indices == 0
            && args.len() == f.params.len() && f.ctors.len() == 2, error)?;
        let first = f.ctors[0].name == base;
        let empty = &f.ctors[usize::from(!first)];
        let full = &f.ctors[usize::from(first)];
        ensure(empty.name == base && empty.fields == 0 && full.name == step, error)?;
        let element = if sequence {
            ensure(if option { full.fields == 1 && full.children.is_empty() }
                else { full.fields == 2 && full.children == [(1, 0, 0)] }, error)?;
            let signature = self.a.fields(self.module, f.first_ctor + u32::from(first), ls, &args)?;
            let Pi(dom, _) = self.a.get(signature) else { return Err(error.into()) };
            Some(dom)
        } else {
            ensure(full.fields == 0, error)?;
            None
        };
        Ok(StateShape { base_first: first, element, option })
    }

    /// The recursor of such a family, with the same result for every value.
    pub(super) fn state_elim(&mut self, ty: E, result: E, d: usize) -> Result<E> {
        let body = self.a.shift(result, 1)?;
        let level = self.carrier_level(result, d)?;
        self.state_elim_over(ty, body, level)
    }

    /// The same with a result that depends on the value.
    pub(super) fn state_elim_over(&mut self, ty: E, motive: E, level: u32) -> Result<E> {
        let (Global(id, ls), args) = self.a.head_args(ty) else { return Err("expected inductive".into()) };
        let rec = self.a.levels.rec(self.module.families[&id].rec, ls, level)?;
        self.a.recursor(rec, &args, ty, motive)
    }
}

// Recover the original block on demand. Constructor signatures retain
// field domains, and recursive applications identify their member.
impl Module {
    /// The entries of the block that starts at `first`.
    pub(super) fn block_entries(&self, first: u32) -> std::ops::Range<u32> {
        let f = &self.families[&first];
        // A record ends with its projections, and other types with their recursors.
        if f.eta { return first..(first + 2..).find(|id| !self.observations.contains_key(id)).unwrap() }
        first..self.families[&(first + f.members - 1)].rec + 1
    }

    pub(super) fn nominal_block(&self, first: u32) -> k::Result<k::Decl> {
        use k::Node::*;
        let f = &self.families[&first];
        let p = f.params.len();
        let univ_params = self.arity(first);
        let signature = |id| self.db.borrow().export(self.db.borrow().decl_type(id)?);
        let split = |mut t: k::Expr, n| {
            let mut domains = vec![];
            while let Pi(a, b) = &*t && domains.len() < n {
                domains.push(a.clone());
                t = b.clone();
            }
            (domains, t)
        };
        let field = |ty: k::Expr| {
            let (tele, target) = split(ty.clone(), usize::MAX);
            let (head, mut args) = target.spine();
            if let Const(id, _) = **head && (first..first+f.members).contains(&id) {
                k::FieldDecl::Rec { member: (id-first) as u16, tele, indices: args.split_off(p) }
            } else { k::FieldDecl::Plain(ty) }
        };
        let mut members = vec![];
        let params = split(signature(first)?, p).0;
        for id in first..first+f.members {
            let family = &self.families[&id];
            let (mut domains, result) = split(signature(id)?, usize::MAX);
            let indices = domains.split_off(p);
            let Sort(level) = &*result else { return Err(k::Error::InvalidBlock) };
            let sort = level.clone();
            if family.co {
                let mut fields = vec![];
                for proj in first+1..family.rec {
                    let (_, ty) = split(signature(proj)?, p+indices.len()+1);
                    // Remove the projection's unused target binder.
                    fields.push(field(k::Fuel::new(GAS).sub(&ty, &Nat.expr())?));
                }
                return Ok(k::Decl::CoInd(k::CoIndDecl { univ_params, params, indices, sort, fields }));
            }
            let mut ctors = vec![];
            for i in 0..family.ctors.len() {
                let (domains, target) = split(signature(family.first_ctor+i as u32)?, usize::MAX);
                let fields = domains.into_iter().skip(p).map(field).collect();
                let result_indices = target.spine().1.split_off(p);
                ctors.push(k::CtorDecl { fields, result_indices });
            }
            members.push(k::IndDecl { indices, sort, ctors });
        }
        Ok(k::Decl::IndBlock(k::IndBlock { eta: f.eta, univ_params, params, members }))
    }
}

impl solve::Arena {
    /// A value made of constructors as a pattern, with `_` for the rest of it.
    #[cold]
    fn pattern_of(&self, module: &Module, x: E) -> String {
        let (mut x, mut over) = (x, 0u64);
        while let Succ(inner) = self.get(x) { (x, over) = (inner, over + 1); }
        let number = match self.get(x) { Zero => Some(0), Lit(n) => Some(n), _ => None };
        if let Some(n) = number.and_then(|n| n.checked_add(over)) { return n.to_string() }
        if over > 0 { return format!("_ + {over}") }
        let parts = |xs: &[E]| xs.iter().map(|&x| self.pattern_of(module, x)).collect::<Vec<_>>().join(", ");
        if let Pair(_, a, b) = self.get(x) { return format!("({})", parts(&[a, b])) }
        let (Global(id, _), args) = self.head_args(x) else { return "_".into() };
        let Some(family) = module.built_by(id) else { return "_".into() };
        let f = &module.families[&family];
        let ctor = &f.ctors[(id - f.first_ctor) as usize];
        let args = &args[f.params.len().min(args.len())..];
        match (&*f.owner, &*ctor.name, args) {
            ("List", "Nil", _) => "[]".into(),
            ("List", "Cons", &[first, rest]) => match &*self.pattern_of(module, rest) {
                "[]" => format!("[{}]", parts(&[first])),
                "_" => format!("[{}, .._]", parts(&[first])),
                more => format!("[{}, {}", parts(&[first]), more.trim_start_matches('[')),
            },
            _ if f.ctors.len() == 1 => format!("⟨{}⟩", parts(args)),
            (_, name, []) => name.into(),
            (_, name, _) => format!("{name}({})", parts(args)),
        }
    }
}
