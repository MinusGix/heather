//! `section<K: Ring>(x: K) { … }` means that every `fn` and `theorem` inside
//! has these parameters in front of its own, as if they were written there. One
//! that calls find out by themselves is left out where nothing mentions it.
//! `namespace Bound<K: Ring> { … }` does that too, and is also a namespace.
use crate::*;
use crate::hash::HashSet;

const HIDDEN: &str = "a statement that mentions every section parameter in braces or angle brackets that its body uses";
const REPEATED: &str = "a name that the section doesn't already use for a parameter";
const UNUSED: &str = "a parameter that something in the section mentions";
const OTHER: &str = "only `fn`, `theorem` and `instance` inside a section with parameters";

struct Sections {
    heads: Vec<(DeclId, Vec<Node<Param>>)>,
    /// Where each name is used, in order.
    used: Vec<(u32, SymId)>,
    /// The parameters that some member has, by where they start.
    kept: HashSet<u32>,
}

impl Sections {
    fn names(&self, span: Span) -> &[(u32, SymId)] {
        let at = |i| self.used.partition_point(|u| u.0 < i);
        &self.used[at(span.start)..at(span.end)]
    }
}

impl Ast<'_> {
    pub fn has_sections(&self) -> bool { self.syntax.iter().any(|s| matches!(s, Surface::Section(..))) }

    /// Write out the sections. The formatter works on the tree before this.
    pub fn splice_sections(&mut self) {
        let sections: Vec<_> = self.syntax.extract_if(.., |s| matches!(s, Surface::Section(..))).filter_map(|s| match s {
            Surface::Section(id, params) => Some((id, params)),
            _ => None,
        }).collect();
        if sections.is_empty() { return }
        let mut used: Vec<_> = self.exprs.iter().filter_map(|e| match &e.kind {
            Expr::Path(path) => Some((path[0].span.start, path[0].kind)),
            _ => None,
        }).collect();
        used.sort_unstable_by_key(|u| u.0);
        let roots = std::mem::take(&mut self.roots);
        self.roots = self.flatten(roots, &[], &mut Sections { heads: sections, used, kept: HashSet::default() });
    }

    fn flatten(&mut self, ids: Vec<DeclId>, around: &[Node<Param>], sections: &mut Sections) -> Vec<DeclId> {
        let mut out = Vec::with_capacity(ids.len());
        for id in ids {
            let span = self[id].span;
            match &mut self.decls[id.0 as usize].kind.item {
                Item::Namespace(name, children) => {
                    let (name, children) = (name.kind, std::mem::take(children));
                    let own = sections.heads.iter().find(|s| s.0 == id).map_or(vec![], |s| s.1.clone());
                    self.check_names(around, &own);
                    let params = joined(around, &own);
                    let members = self.flatten(children, &params, sections);
                    // Nothing would look at its type.
                    if let Some(p) = own.iter().find(|p| !sections.kept.contains(&p.kind.name.span.start)) {
                        self.errors.push(Error { span: p.kind.name.span, expected: UNUSED, found: Kind::Ident });
                    }
                    if self[name] == "section" {
                        out.extend(members);
                        continue
                    }
                    let Item::Namespace(_, children) = &mut self.decls[id.0 as usize].kind.item else { unreachable!() };
                    *children = members;
                }
                _ if around.is_empty() => {}
                Item::Fn(h, _, body) | Item::Theorem(h, _, body) => {
                    let (name, body) = (h.name, self.exprs[body.0 as usize].span);
                    let own = std::mem::take(&mut h.params);
                    let unused = self.unused(Span { start: span.start, end: body.start }, around, sections);
                    self.check_names(around, &own);
                    if sections.names(body).iter().any(|n| unused.contains(&n.1)) {
                        self.errors.push(Error { span: name.span, expected: HIDDEN, found: Kind::Ident });
                    }
                    let kept: Vec<_> = around.iter().filter(|p| !unused.contains(&p.kind.name.kind)).cloned().collect();
                    sections.kept.extend(kept.iter().map(|p| p.kind.name.span.start));
                    let params = joined(&kept, &own);
                    let (Item::Fn(h, ..) | Item::Theorem(h, ..)) = &mut self.decls[id.0 as usize].kind.item else { unreachable!() };
                    h.params = params;
                }
                _ => self.errors.push(Error { span, expected: OTHER, found: Kind::Invalid }),
            }
            out.push(id);
        }
        out
    }

    // Of the parameters that calls leave out, those that occur neither in the
    // statement nor in the type of a parameter that calls do give.
    fn unused(&self, head: Span, around: &[Node<Param>], sections: &Sections) -> Vec<SymId> {
        let mut todo = vec![head];
        let mut missing = Vec::new();
        for p in around {
            let ty = self[p.kind.ty].span;
            if p.kind.generic || p.kind.mode == Mode::Implicit { missing.push((p.kind.name.kind, ty)) } else { todo.push(ty) }
        }
        while let Some(span) = todo.pop() {
            let names = sections.names(span);
            missing.retain(|&(name, ty)| {
                let used = names.iter().any(|n| n.1 == name);
                if used { todo.push(ty) }
                !used
            });
        }
        missing.into_iter().map(|m| m.0).collect()
    }

    fn check_names(&mut self, around: &[Node<Param>], own: &[Node<Param>]) {
        if let Some(p) = own.iter().find(|p| around.iter().any(|q| q.kind.name.kind == p.kind.name.kind)) {
            self.errors.push(Error { span: p.kind.name.span, expected: REPEATED, found: Kind::Ident });
        }
    }
}

fn joined(outer: &[Node<Param>], inner: &[Node<Param>]) -> Vec<Node<Param>> {
    let split = |ps: &[Node<Param>]| ps.partition_point(|p| p.kind.generic);
    let (a, b) = (split(outer), split(inner));
    [&outer[..a], &inner[..b], &outer[a..], &inner[b..]].concat()
}
