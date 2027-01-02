use super::*;


pub(crate) enum Field {
    Plain(E),
    Recursive(u16, Vec<E>, Vec<E>),
}

impl Family {
    pub(crate) fn saturated_constructor(&self, ctor: u32, params: usize, fields: usize) -> bool {
        self.indices == 0 && params == self.params.len() && params != 0
            && ctor.checked_sub(self.first_ctor).and_then(|i| self.ctors.get(i as usize))
                .is_some_and(|c| c.fields == fields && (!self.projections.is_empty() || !c.children.is_empty()))
    }

    /// Whether `fields` arguments fill this constructor.
    pub(crate) fn takes(&self, ctor: u32, fields: usize) -> bool {
        ctor.checked_sub(self.first_ctor).and_then(|i| self.ctors.get(i as usize)).is_some_and(|c| c.fields == fields)
    }

    pub(crate) fn argument(&self, ctor: u32, name: &str) -> Option<usize> {
        let shape = self.ctors.get(ctor.checked_sub(self.first_ctor)? as usize)?;
        shape.labels.iter().position(|s| s == name).map(|i| self.params.len() + i)
            .or_else(|| self.params.iter().position(|s| s == name))
    }

    /// The name of an argument of a constructor.
    pub(crate) fn part(&self, ctor: u32, at: usize) -> Option<&str> {
        let shape = self.ctors.get(ctor.checked_sub(self.first_ctor)? as usize)?;
        Some(shape.labels.get(at.checked_sub(self.params.len())?)?)
    }

    // Angle arguments have already occupied the leading uniform slots.
    pub(crate) fn selects_field(&self, name: &str, occupied: usize) -> bool {
        self.projections.iter().any(|s| s == name)
            && !self.params.iter().skip(occupied).any(|s| s == name)
    }

    pub(crate) fn named_constructor(&self, name: &str) -> Option<u32> {
        self.ctors.iter().position(|c| c.name == name).map(|i| self.first_ctor + i as u32)
    }

    pub(crate) fn first_constructor(&self) -> u32 { self.first_ctor }
    pub(crate) fn constructor_count(&self) -> usize { self.ctors.len() }
    /// All types that are defined together with this one, itself included.
    pub(crate) fn block(&self) -> std::ops::Range<u32> { self.first..self.first + self.members }
    /// Whether no other type is defined together with this one.
    pub(crate) fn alone(&self) -> bool { !self.co && self.members == 1 }

    /// The constructors of a type that isn't recursive.
    pub(crate) fn plain_constructors(&self) -> Option<Vec<u32>> {
        (self.alone() && self.ctors.iter().all(|c| c.children.is_empty())).then(|| (0..self.ctors.len() as u32).map(|i| self.first_ctor + i).collect())
    }

    /// The fields of a constructor that a match recurs on, each with how many
    /// arguments it takes first.
    pub(crate) fn children_of(&self, k: usize) -> Vec<(usize, usize)> {
        self.ctors[k].children.iter().map(|&(field, _, arity)| (field, arity)).collect()
    }

    /// How much an arm of a match gets: the fields, and the results for the children.
    pub(crate) fn inputs_of(&self, k: usize) -> usize { self.ctors[k].fields + self.ctors[k].children.len() }

    pub(crate) fn has_constructor(&self, id: u32) -> bool {
        id.checked_sub(self.first_ctor).is_some_and(|i| (i as usize) < self.ctors.len())
    }

    /// Whether it is one type without indices whose values are finite trees.
    pub(crate) fn is_plain(&self) -> bool {
        !self.co && self.members == 1 && self.indices == 0 && self.ctors.iter().all(|c| c.children.iter().all(|c| c.2 == 0))
    }
    pub(crate) fn has_index(&self) -> bool { !self.co && self.members == 1 && self.indices == 1 && self.ctors.iter().all(|c| c.children.iter().all(|c| c.2 == 0)) }
    /// Whether no value contains another of the same type.
    pub(crate) fn is_flat(&self) -> bool { self.ctors.iter().all(|c| c.children.is_empty()) }
    pub(crate) fn count(&self) -> usize { self.ctors.len() }
    pub(crate) fn nth(&self, i: usize) -> u32 { self.first_ctor + i as u32 }
    /// Which argument of the recursor the branch of a constructor is, where `at`
    /// is that of the value.
    pub(crate) fn branch(&self, ctor: u32, at: usize) -> usize { at - self.indices - self.ctors.len() + (ctor - self.first_ctor) as usize }
    pub(crate) fn first_ctor(&self) -> u32 { self.first_ctor }
    /// How many fields a constructor has, and which of them are recursive.
    pub(crate) fn contents(&self, i: usize) -> (usize, Vec<usize>) {
        let c = &self.ctors[i];
        (c.fields, c.children.iter().map(|c| c.0).collect())
    }
    /// For each recursive field, whether its result needs no arguments.
    pub(crate) fn simple_children(&self, ctor: u32) -> Vec<bool> {
        self.ctors[(ctor - self.first_ctor) as usize].children.iter().map(|c| c.2 == 0).collect()
    }

    pub(crate) fn constructor(&self) -> Result<u32> {
        ensure(!self.co && self.ctors.len() == 1, "expected record")?;
        Ok(self.first_ctor)
    }
    pub(crate) fn constructors(&self) -> std::ops::Range<u32> { self.first_ctor..self.first_ctor + self.ctors.len() as u32 }
}

impl Module {
    /// Which argument of its recursor a value of a family is.
    pub(crate) fn scrutinee(&self, id: u32) -> Option<usize> {
        let f = self.families.get(&id)?;
        if f.co || f.eta { return None }
        let first = f.first + f.members;
        let minors = self.families[&f.first].rec - first;
        Some(self.modes_of(id).len() + f.members as usize + minors as usize + f.indices)
    }
}

#[derive(Clone)]
pub(crate) struct Family {
    pub(crate) class: bool,
    pub prop: bool,
    pub linear: bool,
    pub(crate) parents: Vec<u32>,
    pub(crate) owner: String,
    pub(crate) params: Vec<String>,
    pub(crate) eta: bool,
    pub(crate) rec: u32,
    pub(crate) indices: usize,
    pub(crate) co: bool,
    pub(crate) first: u32,
    pub(crate) members: u32,
    pub(crate) first_ctor: u32,
    pub(crate) ctors: Vec<Shape>,
    pub(crate) projections: Vec<String>,
    /// Operators and the fields they mean.
    pub(crate) operators: Vec<(String, usize)>,
    /// For a field written `∀ { x: A }, …`, which of its arguments calls leave out.
    pub(crate) hidden: Vec<(usize, Vec<bool>)>,
    /// What the arguments of a field are called, `""` for those without a name.
    pub(crate) called: Vec<(usize, Vec<Argument>)>,
    /// Field indices (offset by parents) marked `prop`.
    pub(crate) prop_fields: Vec<usize>,
}

impl Family {
    /// Whether a constructor of this type takes a value of it, or of one declared with it.
    pub(crate) fn recursive(&self) -> bool { self.members > 1 || self.ctors.iter().any(|c| !c.children.is_empty()) }
}

/// The fields marked `prop`, when `parents` come before them.
pub(crate) fn prop_fields(ast: &s::Ast<'_>, fields: &[s::Node<s::Field>], parents: usize) -> Vec<usize> {
    ast.syntax.iter().filter_map(|note| {
        let s::Surface::PropField(name) = note else { return None };
        let i = fields.iter().position(|f| f.kind.name.span == name.span)?;
        Some(parents + i)
    }).collect()
}

/// The fields that hide arguments, when `parents` come before them.
pub(crate) fn hidden_fields(ast: &s::Ast<'_>, fields: &[s::Node<s::Field>], parents: usize) -> Vec<(usize, Vec<bool>)> {
    fields.iter().enumerate().map(|(i, f)| (parents + i, hidden_arguments(ast, f.kind.value))).filter(|h| !h.1.is_empty()).collect()
}

/// What the type of a field calls one of its arguments, and the tactic that
/// finds it for a call that leaves it out.
#[derive(Clone, Debug, Default)]
pub(crate) struct Argument { pub name: String, pub tactic: Option<String> }

impl Module {
    /// The fields whose calls can run a tactic, and which.
    pub fn field_tactics(ast: &s::Ast<'_>, fields: &[s::Node<s::Field>]) -> Vec<(s::Name, Vec<String>)> {
        called_fields(ast, fields, 0).into_iter()
            .map(|(i, args)| (fields[i].kind.name, args.into_iter().filter_map(|a| a.tactic).collect::<Vec<_>>()))
            .filter(|f| !f.1.is_empty()).collect()
    }
}

/// The arguments of the fields that name any.
pub(crate) fn called_fields(ast: &s::Ast<'_>, fields: &[s::Node<s::Field>], parents: usize) -> Vec<(usize, Vec<Argument>)> {
    fields.iter().enumerate().map(|(i, f)| {
        let found = field_params(ast, f.kind.value).into_iter().map(|p| p.map_or_else(Argument::default, |p| Argument {
            name: ast[p.kind.name.kind].to_owned(),
            tactic: given(ast, p).and_then(|x| defaults::default_tactic(ast, x)).map(str::to_owned),
        }));
        (parents + i, found.collect::<Vec<_>>())
    }).filter(|f| f.1.iter().any(|arg| !arg.name.is_empty())).collect()
}

/// What a parameter has after `:=`.
pub(crate) fn given(ast: &s::Ast<'_>, p: &s::Node<s::Param>) -> Option<Index> {
    let i = ast.defaults.binary_search_by_key(&p.kind.ty.0, |x| x.0.0).ok()?;
    Some(ast.defaults[i].1)
}

/// The arguments that the type of a field takes. Those of `A → B` have no name.
pub(crate) fn field_params<'s>(ast: &'s s::Ast<'_>, mut ty: Index) -> Vec<Option<&'s s::Node<s::Param>>> {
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
pub(crate) fn hidden_arguments(ast: &s::Ast<'_>, mut ty: Index) -> Vec<bool> {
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
pub(crate) enum Test {
    Path(s::PatId),
    /// `⟨a, b, …⟩`, from the pattern at this position on.
    Tuple(s::PatId, usize),
    Nat(u64),
    /// Any constructor, with an arm of its own for each: `match (a, b) { _ => e }`.
    Each,
}

/// The constructor of a branch.
#[derive(Clone, Copy)]
pub(crate) struct Case<'a> {
    pub(crate) name: &'a str,
    /// The names of its fields.
    pub(crate) labels: &'a [String],
    pub(crate) fields: usize,
    /// How many results of the recursion come with them.
    pub(crate) ih: usize,
    /// `(family_id, ctor_id)` when splitting a nominal family.
    pub(crate) origin: Option<(u32, u32)>,
}

#[derive(Clone)]
pub(crate) struct Row {
    pub(crate) arm: usize,
    pub(crate) test: Option<Test>,
    pub(crate) columns: Vec<(usize, Test)>,
    pub(crate) bindings: Vec<(usize, s::Name)>,
}

pub(crate) struct Matrix<'a> {
    pub(crate) arms: &'a [s::Node<s::Arm>],
    pub(crate) used: Vec<bool>,
    pub(crate) inferred: Option<E>,
    pub(crate) recursive: bool,
    // The flag tells whether it is a fact, which may have no name.
    pub(crate) general: Vec<(Option<SymId>, bool, usize)>,
    pub(crate) varied: u64,
    pub(crate) nat_motive: Option<E>,
    // Context positions, in order, whose bindings the next split generalizes.
    pub(crate) rebind: Vec<usize>,
    // Where the splits of this match begin.
    pub(crate) first: usize,
    // Where the values are, if it is on several.
    pub(crate) values: Vec<usize>,
    // A name for the equation of each case, and where the value is.
    pub(crate) equation: Option<(s::Name, usize)>,
    // Whether the goal has a call written out that goes on with the value.
    pub(crate) written: bool,
    // Whether the goal mentions the value being matched.
    pub(crate) dependent: bool,
    // Whether the next split also collects the results at everything below.
    pub(crate) below: bool,
    // The constructors around the place that is checked now.
    pub(crate) case: Vec<String>,
    // How many cases a final `_` stood for, and those that it doesn't prove.
    pub(crate) others: usize,
    pub(crate) failed: Vec<(String, Box<Error>)>,
    // The values of the arms, as functions of what is generalized.
    pub(crate) leaves: Vec<E>,
    // The same from an earlier time, to put them together again.
    pub(crate) known: Option<std::vec::IntoIter<E>>,
}

/// Something in scope that a match abstracts over.
#[derive(Clone, Copy)]
pub(crate) struct General {
    // From the end of the context.
    pub(crate) index: usize,
    pub(crate) name: Option<SymId>,
    pub(crate) ty: E,
    // Only here since its type mentions the value.
    pub(crate) follows: bool,
}

impl Matrix<'_> {
    /// Every case in which the final `_` failed, as one error.
    pub(crate) fn all_proved(&mut self) -> Result<()> {
        Error::each("`_`", std::mem::take(&mut self.failed), self.others, "cases").map_or(Ok(()), Err)
    }
}

// The rows of a match, by the constructor that they test for.
pub(crate) struct Rows<'a> {
    pub(crate) rows: Vec<Row>,
    pub(crate) named: Vec<(&'a str, u32)>,
    /// These apply to every constructor.
    pub(crate) any: Vec<u32>,
}

impl<'a> Rows<'a> {
    pub(crate) fn new(ast: &s::Ast<'a>, rows: Vec<Row>) -> Self {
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
    pub(crate) fn of(&self, name: &str) -> impl Iterator<Item = &Row> {
        let from = self.named.partition_point(|r| r.0 < name);
        let mut found: Vec<_> = self.named[from..].iter().take_while(|r| r.0 == name).map(|r| r.1).chain(self.any.iter().copied()).collect();
        found.sort_unstable();
        found.into_iter().map(|i| &self.rows[i as usize])
    }
}

/// One constructor of a match, around an arm. Later splits can take its fields
/// apart. Nothing here is updated for that. See [Elab::standing].
pub(crate) struct Split {
    pub(crate) refined: Option<Refined>,
    /// How many entries the context had with the fields.
    pub(crate) depth: usize,
    /// The positions whose bindings are generalized. Copies of them follow.
    pub(crate) moved: Vec<usize>,
}

/// A context position that was split, with the constructor that stands there in
/// this branch. Values that depend on the position have the constructor in their
/// types, so its name has to mean it too.
#[derive(Clone, Copy)]
pub(crate) struct Refined {
    pub(crate) pos: usize,
    pub(crate) value: E,
    // The constructor's own type, where its indices can differ from the ones
    // that the position was declared with.
    pub(crate) ty: Option<E>,
}

/// What a name means now, after all splits.
#[derive(Clone, Copy)]
pub(crate) struct Standing {
    pub pos: usize,
    pub value: E,
    pub ty: E,
}

#[derive(Clone, Copy)]
pub(crate) enum KnownIndex {
    Zero,
    Succ(E),
    // Constructor `k`, without fields, of a plain enumeration.
    Case { family: u32, ls: u32, k: usize },
}

impl KnownIndex {
    // Different constructors can't be the same index.
    pub(crate) fn clashes(self, other: KnownIndex) -> bool {
        match (self, other) {
            (KnownIndex::Zero, KnownIndex::Succ(_)) | (KnownIndex::Succ(_), KnownIndex::Zero) => true,
            (KnownIndex::Case { family: f, k, .. }, KnownIndex::Case { family: g, k: l, .. }) => f == g && k != l,
            _ => false,
        }
    }
}

#[derive(Clone)]
pub(crate) struct Shape {
    pub(crate) name: String,
    // Published as `Type::name` alone.
    pub(crate) shared: bool,
    pub(crate) fields: usize,
    pub(crate) labels: Vec<String>,
    // Field position and destination member for each IH.
    pub(crate) children: Vec<(usize, u16, usize)>,
}

/// One type of a block, with what its checked declaration doesn't say.
pub(crate) struct Member {
    pub name: String,
    pub class: bool,
    pub prop: bool,
    pub linear: bool,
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
    pub prop_fields: Vec<usize>,
}

pub(crate) fn is_class(ast: &s::Ast<'_>, h: &s::Header) -> bool {
    ast.syntax.iter().any(|note| matches!(note, s::Surface::Class(id, _)
        if matches!(&ast[*id].kind.item, Item::Struct(c, ..) if c.name == h.name)))
}

pub(crate) fn is_prop(ast: &s::Ast<'_>, h: &s::Header) -> bool {
    ast.syntax.iter().any(|note| matches!(note, s::Surface::Prop(id)
        if matches!(&ast[*id].kind.item, Item::Inductive(c, ..) | Item::Struct(c, ..) if c.name == h.name)))
}

pub(crate) fn is_linear(ast: &s::Ast<'_>, h: &s::Header) -> bool {
    ast.syntax.iter().any(|note| matches!(note, s::Surface::Linear(id)
        if matches!(&ast[*id].kind.item, Item::Inductive(c, ..) | Item::Struct(c, ..) if c.name == h.name)))
}

pub(crate) struct Header<'a> {
    pub(crate) item: &'a Item,
    pub(crate) h: &'a s::Header,
    pub(crate) indices: Vec<(Option<s::Name>, Index)>,
    pub(crate) sort: Option<Index>,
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

pub(crate) struct Lowered {
    pub(crate) parents: Vec<Vec<instance::Head>>,
    pub(crate) univ_params: u16,
    pub(crate) defaults: Vec<defaults::DefaultArg>,
    pub(crate) field_defaults: Vec<defaults::DefaultArg>,
    /// The fields that take something as `&mut`, by position.
    pub(crate) lends: Vec<(usize, Lends)>,
    pub(crate) params: Vec<k1_arena::ExprId>,
    pub(crate) decl: IndDecl,
    pub(crate) shapes: Vec<Shape>,
    pub(crate) projections: Vec<String>,
    pub(crate) rec_refs: Vec<(s::Span, u16)>,
}

impl Module {
    pub(crate) fn block(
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
        let _phase = trace::phase_of("elab", "inductive");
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
        let mut unannotated = vec![];
        for header in headers {
            let h = header.h;
            let unannotated_member = matches!(header.item, Item::Inductive(_, None, _));
            ensure(h.universes.iter().map(|n| n.kind).eq(first.universes.iter().map(|n| n.kind)),
                   "different mutual universes")?;
            ctx.clear();
            let name = self.qualified(ast[h.name.kind]).into_owned();
            let class = is_class(ast, h);
            let prop = is_prop(ast, h);
            let linear = is_linear(ast, h);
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
                    self.publish(None, univ_params, &[], &checked, GAS, accept)
                } else { self.db.get_mut().add_coind(block, GAS) }.map_err(|e| Error::kernel(e, "K1 rejected coinductive"))?;
                let first = range.start;
                self.register_coind(range, block, Member { name, class, prop: false, linear: false, labels, modes, parents, ctors: vec![], projections, defaults, field_defaults, operators: vec![], hidden: vec![], called: vec![], prop_fields: vec![] });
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
            unannotated.push(unannotated_member);
            field_lends.extend(lends);
            let ctors = shapes.into_iter().map(|shape| (self.published(&name, &shape), shape)).collect();
            let hidden = if let Item::Struct(_, _, fs) = item { hidden_fields(ast, fs, projections.len() - fs.len()) } else { vec![] };
            let called = if let Item::Struct(_, _, fs) = item { called_fields(ast, fs, projections.len() - fs.len()) } else { vec![] };
            let prop_fields = if let Item::Struct(_, _, fs) = item { prop_fields(ast, fs, projections.len() - fs.len()) } else { vec![] };
            metadata.push(Member { name, class, prop, linear, labels, modes, parents, ctors, projections, defaults, field_defaults, operators, hidden, called, prop_fields });
        }
        if block.members.len() > 1 {
            loop {
                let mut changed = false;
                for i in 0..block.members.len() {
                    if !unannotated[i] { continue }
                    let mut sort = block.members[i].sort.clone();
                    for ctor in &block.members[i].ctors {
                        for field in &ctor.fields {
                            if let FieldDecl::Rec { member, .. } = field {
                                sort = sort.max(&block.members[*member as usize].sort);
                            }
                        }
                    }
                    if sort != block.members[i].sort {
                        block.members[i].sort = sort;
                        changed = true;
                    }
                }
                if !changed { break }
            }
        }
        let checked = Checked::Block(block);
        let Checked::Block(block) = &checked else { unreachable!() };
        self.settled()?;
        let _checking = trace::phase_of(trace::KERNEL, "declarations");
        let range = if self.tactics.as_ref().is_some_and(|s| !s.pending.is_empty()) {
            self.publish(None, block.univ_params, &[], &checked, GAS, accept)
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
    pub(crate) fn register_coind(&mut self, range: std::ops::Range<u32>, block: &CoIndDecl, member: Member) {
        let Member { name, labels, modes, projections, defaults, .. } = member;
        self.record_params(range.start..range.end - 1, block.univ_params);
        self.recursors.insert(range.end - 1, range.start);
        self.count = range.end as usize;
        self.register(&name, range.start, modes.into_iter().map(Parameter::unnamed).collect::<std::sync::Arc<[_]>>());
        if !defaults.is_empty() { self.defaults.insert(range.start, defaults); }
        for (i, field) in block.fields.iter().enumerate() {
            let recursive = matches!(field, FieldDecl::Rec { .. });
            self.observations.insert(range.start + 1 + i as u32, (range.start, recursive));
        }
        self.families.insert(range.start, Family {
            class: false, prop: false, linear: false, parents: vec![], eta: false, owner: name, params: labels, rec: range.end - 1, ctors: vec![], projections, operators: vec![], hidden: vec![], called: vec![], prop_fields: vec![], indices: block.indices.len(),
            co: true, first: range.start, members: 1, first_ctor: range.start + 1,
        });
    }

    /// Enter the names of a block that was published at `range`. A parent of a
    /// class is an instance, which goes to `instance`.
    pub(crate) fn register_block(&mut self, range: std::ops::Range<u32>, block: &IndBlock, members: Vec<Member>, lends: Vec<(usize, Lends)>,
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
        if !self.imported_parent_keys.contains_key(&range.start)
            && members.iter().any(|m| !m.parents.is_empty())
        {
            let cap: Box<[_]> = members
                .iter()
                .map(|m| m.parents.iter().map(|k| k.clone().into_boxed_slice()).collect())
                .collect();
            self.imported_parent_keys.insert(range.start, CachedParentKeys::from_members(cap));
        }
        let mut ctor = range.start + size;
        for (i, member) in members.into_iter().enumerate() {
            let Member { name, class, prop, linear, labels, modes, parents, ctors, projections, defaults, field_defaults, operators, hidden, called, prop_fields } = member;
            let id = range.start + i as u32;
            let rec = if block.eta { id } else { end + i as u32 };
            let mut ctor_modes = vec![Parameter::unnamed(Mode::Implicit); block.params.len()];
            for (slot, &mode) in ctor_modes.iter_mut().zip(&modes) {
                if mode == Mode::Inst { slot.mode = Mode::Inst; }
            }
            self.register(&name, id, modes.into_iter().map(Parameter::unnamed).collect::<std::sync::Arc<[_]>>());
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
                for &field in &prop_fields {
                    self.prop_projections.insert(id + 2 + field as u32);
                }
            } else {
                self.recursors.insert(rec, id);
            }
            let operates = !operators.is_empty();
            self.families.insert(id, Family {
                class, prop, linear, parents: superclasses, eta: block.eta, owner: name, params: labels, rec, projections, indices: block.members[i].indices.len(),
                ctors: ctors.into_iter().map(|c| c.1).collect(),
                operators, hidden, called, prop_fields, co: false, first: range.start, members: size, first_ctor,
            });
            if operates { self.operator_classes.push(id); }
        }
    }

    // The name of a constructor, given the full name of its type.
    pub(crate) fn published(&self, family: &str, shape: &Shape) -> String {
        if shape.shared { format!("{family}::{}", shape.name) } else { self.qualified(&shape.name).into_owned() }
    }

    pub(crate) fn lower_member(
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
            let unannotated = matches!(item, Item::Struct(_, None, _) | Item::Inductive(_, None, _) | Item::Coinductive(_, None, _));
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
                                let (t, level) = el.ty(dom, 0)?;
                                if unannotated { sort = el.a.levels.max(sort, level)?; }
                                el.ctx.push((None, t));
                            } else {
                                let level = el.params(ps, 0)?;
                                if unannotated { sort = el.a.levels.max(sort, level)?; }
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
                        if unannotated {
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
pub(crate) struct Telescope {
    pub(crate) rest: E,
    pub(crate) given: Vec<E>,
}
impl Telescope {
    pub(crate) fn new(ty: E) -> Self { Self { rest: ty, given: vec![] } }
    /// What [Arena::next_argument] gave, for [Elab::argument].
    pub(crate) fn after(&self, rest: E) -> Rest<'_> { Rest { rest, given: &self.given } }
}
/// What follows an argument in a function's type, under its binder. The
/// arguments before it are still to be put in.
#[derive(Clone, Copy)]
pub(crate) struct Rest<'a> {
    pub(crate) rest: E,
    pub(crate) given: &'a [E],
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
    pub(crate) fn close_arms(&mut self, module: &Module, fold: E, parent: u32) -> Result<E> {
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

    pub(crate) fn close_recursive_fold(&mut self, module: &Module, original: E, parent: u32) -> Result<E> {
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

    pub(crate) fn head_args(&self, e: E) -> (solve::Node, Vec<E>) {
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
    pub(crate) fn head_arity(&self, mut f: E) -> usize {
        let mut n = 0;
        while let Lam(_, body) = self.get(f) { (f, n) = (body, n + 1) }
        n
    }
    /// The first part of [Self::head_args].
    pub(crate) fn head_of(&self, mut e: E) -> solve::Node {
        while let App(f, _) = self.get(e) { e = f }
        self.get(e)
    }
    /// The rest of a function type after an argument. If that is a record given
    /// by its fields, `r.x` in the rest becomes what `x` was given. Otherwise a
    /// literal over several classes names each parent in full in every law of
    /// the next one, and a term as a tree grows by that factor at each level.
    pub(crate) fn supply(&mut self, module: &Module, rest: E, arg: E) -> Result<E> {
        let after = self.sub(rest, arg)?;
        let arg = self.zonk(arg)?;
        if !self.is_record(module, arg) { return Ok(after) }
        let after = self.zonk(after)?;
        self.given_fields(module, after, &mut HashMap::default(), 0)
    }

    /// The next argument's type, and what follows it.
    pub(crate) fn next_argument(&mut self, module: &Module, t: &mut Telescope, d: usize) -> Result<(E, E)> {
        if !matches!(self.get(t.rest), Pi(..)) { self.whole(t)?; }
        let (dom, rest) = self.function(module, t.rest, d)?;
        Ok((if t.given.is_empty() { dom } else { self.instantiate(dom, &t.given)? }, rest))
    }
    /// [Self::supply] for a call: `rest` is what [Self::next_argument] gave.
    pub(crate) fn give(&mut self, module: &Module, t: &mut Telescope, rest: E, arg: E) -> Result<()> {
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
    pub(crate) fn whole(&mut self, t: &mut Telescope) -> Result<E> {
        if !t.given.is_empty() { t.rest = self.instantiate(t.rest, &t.given)?; }
        t.given.clear();
        Ok(t.rest)
    }
    pub(crate) fn is_record(&self, module: &Module, x: E) -> bool {
        let Global(ctor, _) = self.head_of(x) else { return false };
        module.built_by(ctor).is_some_and(|of| module.families[&of].eta)
    }

    /// The type that a goal unfolds to, to build a value of it. What the
    /// definitions leave in its arguments goes into every field's type, so
    /// `r.x` becomes what `x` was given there too.
    pub(crate) fn built(&mut self, module: &Module, goal: E, d: usize) -> Result<E> {
        let ty = self.whnf(module, goal, d)?;
        if self.head_of(ty) == self.head_of(goal) { return Ok(ty) }
        let ty = self.zonk(ty)?;
        self.given_fields(module, ty, &mut HashMap::default(), 0)
    }

    /// `r.x` as what `x` was given, for each record in a term that shows its fields.
    pub(crate) fn fields_shown(&mut self, module: &Module, x: E) -> Result<E> { self.given_fields(module, x, &mut HashMap::default(), 0) }

    pub(crate) fn given_fields(&mut self, module: &Module, x: E, memo: &mut HashMap<E, E>, d: usize) -> Result<E> {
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

    pub(crate) fn apply(&mut self, mut f: E, args: &[E]) -> Result<E> {
        self.levels.charge(args.len())?;
        for &x in args {
            f = self.put(App(f, x))?
        }
        Ok(f)
    }
    // The argument stack is reversed. Consume the saturated prefix only,
    // leaving applications of the result for the head reduction loop.
    /// Which argument of a recursor is taken apart.
    pub(crate) fn major(module: &Module, rec: u32) -> Option<usize> {
        let id = module.recursors.get(&rec)?;
        let family = &module.families[id];
        let minors = module.modes_of(*id).len() + family.members as usize;
        let ctors = module.families[&family.first].rec - (family.first + family.members);
        (!family.co).then_some(minors + ctors as usize + family.indices)
    }

    pub(crate) fn iota(
        &mut self, module: &Module, rec: u32, level: u32, stack: &mut Vec<E>, d: usize,
    ) -> Result<Option<E>> {
        let Some(&id) = module.recursors.get(&rec) else { return Ok(None) };
        let family = &module.families[&id];
        if family.co { return Ok(None) }
        let first_rec = module.families[&family.first].rec;
        let first_ctor = family.first + family.members;
        let params = module.modes_of(id).len();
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
    pub(crate) fn index_domains(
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
    pub(crate) fn recursor(&mut self, rec: solve::Node, params: &[E], ty: E, body: E) -> Result<E> {
        let mut r = self.put(rec)?;
        for &p in params {
            r = self.put(App(r, p))?
        }
        let motive = self.put(Lam(ty, body))?;
        self.put(App(r, motive))
    }
    pub(crate) fn bind(&mut self, ds: &[(Option<SymId>, E)], mut body: E) -> Result<E> {
        for &(name, t) in ds.iter().rev() { body = self.binder(Lam(t, body), name)? }
        Ok(body)
    }
    // The same for an arm, whose parts lie at `start` in the context.
    pub(crate) fn bind_arm(&mut self, ds: &[(Option<SymId>, E)], start: usize, mut body: E) -> Result<E> {
        for (i, &(name, t)) in ds.iter().enumerate().rev() {
            let part = self.parts.iter().find(|p| p.0 == start + i).map(|p| p.1);
            body = self.binder(Lam(t, body), name.or(part))?;
        }
        self.parts.retain(|p| p.0 < start);
        Ok(body)
    }
    pub(crate) fn bind_pi(&mut self, ds: &[(Option<SymId>, E)], mut body: E) -> Result<E> {
        for &(name, t) in ds.iter().rev() { body = self.binder(Pi(t, body), name)? }
        Ok(body)
    }
    // The types of a function field's first `arity` arguments.
    pub(crate) fn telescope(&self, mut ty: E, arity: usize) -> Result<Vec<(Option<SymId>, E)>> {
        let mut tele = vec![];
        for _ in 0..arity {
            let Pi(a, b) = self.get(ty) else { return Err("missing child domain".into()) };
            tele.push((None, a));
            ty = b;
        }
        Ok(tele)
    }
    pub(crate) fn fields(&mut self, module: &Module, id: u32, ls: u32, args: &[E]) -> Result<E> {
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
pub(crate) fn refers_to(expr: &s::Node<X>, sym: SymId, scopes: &HashMap<SymId, Vec<Span>>) -> bool {
    matches!(&expr.kind, X::Path(path) if path.len() == 1 && path[0].kind == sym)
        && !scopes.get(&sym).is_some_and(|ranges| ranges.iter().any(|r| r.start <= expr.span.start && expr.span.end <= r.end))
}

