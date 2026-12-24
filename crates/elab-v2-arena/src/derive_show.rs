//! `generate show(T);` gives the text of a value as one writes the value:
//! `Red`, `Circle(3)`, `Point { x: 1, y: 2 }`.
//!
//! The instance is written as text and read like any other declaration. For
//! `inductive Shape { Dot, Circle(size: Nat), Both(l: Shape, r: Shape) }` it is
//!
//! ```text
//! instance Show<Shape> {
//!     shown := λ value => match value {
//!         Shape::Dot => f"Dot",
//!         Shape::Circle(a0) => f"Circle({a0})",
//!         Shape::Both(a0, a1) with (h0, h1) => f"Both({h0}, {h1})",
//!     }
//! }
//! ```
use super::*;
use derive_wire::Request;
use heather_k1_derive as builder;

/// What the names of the type and of the class are in that text. No program can
/// change what they mean.
const TYPE: &str = "T'";
const CLASS: &str = "Show'";

enum Part { Value, Itself, Proof }

impl Module {
    /// What a name in the text that is being read stands for.
    pub(super) fn means_here(&self, target: u32, name: &str) -> Option<u32> {
        match name {
            TYPE => Some(target),
            CLASS => self.show_class(),
            _ => self.families[&target].named_constructor(name.strip_prefix(TYPE)?.strip_prefix("::")?),
        }
    }

    pub(super) fn generate_show(&mut self, ast: &s::Ast<'_>, req: &Request, target: u32, block: &k::IndBlock,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<u32>
    {
        if self.show_class().is_none() { return Err(tactics::err(format!("this needs `Show` from `{0}`. Add `import {0};`", format::HOME))) }
        let parts = self.parts_to_show(ast, req, target, block, scratch)?;
        let source = self.instance_text(target, block, &parts);
        let mut text: std::borrow::Cow<'_, s::Ast<'_>> = std::borrow::Cow::Owned(s::parse_file(&source));
        let [root] = text.roots[..] else { return Err("generated instance".into()) };
        ensure(text.errors.is_empty(), "generated instance")?;
        self.generating = Some(target);
        let records = std::mem::replace(&mut self.record_info, false);
        let made = self.expand_bounds(&mut text, root).and_then(|_| self.item(&text, root, accept, scratch));
        self.generating = None;
        self.record_info = records;
        // A place in that text means nothing to anybody.
        made.map_err(|e| if e.wants_more() || e.is_resource_error() { e } else { tactics::err(format!("`show` can't be generated for this type: {}", e.message)) })?;
        Ok(self.count as u32 - 1)
    }

    /// The fields of each constructor.
    fn parts_to_show(&self, ast: &s::Ast<'_>, req: &Request, target: u32, block: &k::IndBlock, scratch: &mut Scratch) -> Result<Vec<Vec<Part>>> {
        let n = block.params.len();
        let refused = |e| self.refused(req, target, n, e);
        let block = builder::small(block).map_err(refused)?;
        let [member] = &block.members[..] else { return Err(refused(builder::Error::Mutual)) };
        if !member.indices.is_empty() { return Err(refused(builder::Error::Indexed)) }
        let Scratch { arena, ctx, children, .. } = scratch;
        arena.reset();
        ctx.clear();
        let mut el = Elab::new(ast, self, arena, ctx, children);
        for dom in &block.params {
            let k::Node::Sort(_) = &**dom else { return Err(refused(builder::Error::Parameters)) };
            let dom = el.a.proof(self, dom, &mut HashMap::default(), 0)?;
            el.ctx.push((None, dom));
        }
        member.ctors.iter().enumerate().map(|(i, ctor)| {
            el.ctx.truncate(n);
            ctor.fields.iter().enumerate().map(|(j, field)| {
                let (part, ty) = match field {
                    k::FieldDecl::Rec { tele, .. } if !tele.is_empty() => return Err(refused(builder::Error::FunctionField((i, j)))),
                    // Nothing can depend on it.
                    k::FieldDecl::Rec { .. } => (Part::Itself, E::NAT),
                    k::FieldDecl::Plain(e) => {
                        let ty = el.a.proof(self, e, &mut HashMap::default(), 0)?;
                        if matches!(el.a.get(ty), Var(_)) { (Part::Value, ty) }
                        else if el.is_claim(ty, 0)? { (Part::Proof, ty) }
                        else if matches!(el.a.get(ty), Pi(..)) { return Err(refused(builder::Error::FunctionField((i, j)))) }
                        else {
                            el.has_text(ty).map_err(|e| if e.message == instance::NONE || e.message == instance::DEEP {
                                let shown = el.format_local(ty, el.ctx.len());
                                tactics::err(format!("{} can't be shown: there is no instance of `Show<{shown}>`", self.field_of(target, n, (i, j))))
                            } else { e })?;
                            (Part::Value, ty)
                        }
                    }
                };
                el.ctx.push((None, ty));
                Ok(part)
            }).collect()
        }).collect()
    }

    fn instance_text(&self, target: u32, block: &k::IndBlock, parts: &[Vec<Part>]) -> String {
        let family = &self.families[&target];
        let params: Vec<_> = (0..block.params.len()).map(|i| format!("A{i}")).collect();
        let bounds: Vec<_> = params.iter().map(|p| format!("{p}: {CLASS}")).collect();
        let list = |xs: Vec<String>| if xs.is_empty() { String::new() } else { format!("<{}>", xs.join(", ")) };
        let arms: String = family.ctors.iter().zip(parts).map(|(ctor, parts)| {
            let mut own = 0;
            let mut shown = vec![];
            for (i, part) in parts.iter().enumerate() {
                let text = match part {
                    Part::Proof => continue,
                    Part::Value => format!("{{a{i}}}"),
                    Part::Itself => { own += 1; format!("{{h{}}}", own - 1) }
                };
                // The fields of a record have names.
                shown.push(match family.projections.get(i) { Some(name) if family.eta => format!("{name}: {text}"), _ => text });
            }
            let names = |c: char, n: usize| (0..n).map(|i| format!("{c}{i}")).collect::<Vec<_>>().join(", ");
            let given = if parts.is_empty() { String::new() } else { format!("({})", names('a', parts.len())) };
            let with = if own == 0 { String::new() } else { format!(" with ({})", names('h', own)) };
            let text = match (family.eta, shown.is_empty()) {
                (true, true) => format!("{} {{{{}}}}", family.owner.rsplit("::").next().unwrap()),
                (true, false) => format!("{} {{{{ {} }}}}", family.owner.rsplit("::").next().unwrap(), shown.join(", ")),
                (false, true) => ctor.name.clone(),
                (false, false) => format!("{}({})", ctor.name, shown.join(", ")),
            };
            format!("{TYPE}::{}{given}{with} => f\"{text}\", ", ctor.name)
        }).collect();
        format!("instance{} {CLASS}<{TYPE}{}> {{ shown := λ value => match value {{ {arms}}} }}", list(bounds), list(params))
    }
}
