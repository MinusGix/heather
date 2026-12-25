//! `h.f(…)`, where the type of `h` is a name that stands for something else, as
//! `Deriv(d, f, p)` stands for a `∀`. See
//! `docs/language/calls-and-bundles-design.md`.
//!
//! The type is read as it is written first, and then unfolded a step at a time.
//! At each step it has a name, and `f` is looked up in the namespace of that
//! name. An action's `bind` is found in the same way (`Elab::action_bind`).
use super::*;
use k1_arena::Tag;

/// What `h.f` means: the declaration, the type of `h` at the step where it was
/// found, with the name of that type, and which parameter `h` fills.
pub(super) struct Method { pub id: u32, pub ty: E, pub slot: usize }

impl Module {
    /// Which parameter the value before the dot fills: the first one that is
    /// about `owner`, counting only those that are written at a call.
    pub(super) fn receiver_slot(&self, id: u32, owner: u32) -> Option<usize> {
        let modes = self.modes.get(&id).map_or(&[][..], Vec::as_slice);
        let db = self.db.borrow();
        let mut ty = db.decl_type(id).ok()?;
        let mut written = 0;
        for i in 0.. {
            let node = db.view(ty).filter(|n| n.tag == Tag::Pi)?;
            let (dom, rest) = (node.children().next()?, node.children().nth(1)?);
            ty = rest;
            if modes.get(i).is_some_and(|p| matches!(p.mode, Mode::Implicit | Mode::Inst)) { continue }
            let mut head = db.view(dom)?;
            while head.tag == Tag::App { let f = head.children().next()?; head = db.view(f)?; }
            if head.tag == Tag::Const && head.operands[0] == owner { return Some(written) }
            written += 1;
        }
        None
    }
}

impl Elab<'_, '_> {
    /// The value before a dot. If a theorem gives it and still takes arguments,
    /// they are left out, as in `hf.mul(hg).add(hk)`.
    pub(super) fn before_dot(&mut self, obj: Index, d: usize) -> Result<(E, E)> {
        let (x, ty) = self.infer(obj, d)?;
        if let Some(variables) = self.without_kept(x, ty)? { return Ok(variables) }
        if self.open_holes || !matches!(self.ast[super::strip_groups(self.ast, obj)].kind, X::Path(_) | X::Project(..) | X::Call(..))
            || !matches!(self.a.get(self.a.solved(ty)), Pi(..)) || !self.leaves_out(x) { return Ok((x, ty)) }
        // Something has to have a name at the end.
        let mut end = self.a.zonk(ty)?;
        while let Pi(_, rest) = self.a.get(end) { end = rest; }
        if !matches!(self.a.head_of(end), Global(..) | Id(..)) { return Ok((x, ty)) }
        self.fill_rest(obj, (x, ty), usize::MAX)
    }

    /// A method in the namespace of the type's name, or of what that stands for.
    /// A struct ends the search, since it has fields too. A name that takes no
    /// such value, as `Deriv::pow`, is passed over.
    pub(super) fn named_method(&mut self, ty: E, field: &str, d: usize) -> Result<Option<Method>> {
        let mut ty = self.a.beta(ty)?;
        loop {
            self.a.tick(d)?;
            let Global(owner, _) = self.a.head_of(ty) else { return Ok(None) };
            if self.module.families.contains_key(&owner) { return Ok(None) }
            if !matches!(self.module.definitions.get(owner as usize), Some(Some(_))) { return Ok(None) }
            let key = self.module.declared_name(owner).map(|name| format!("{name}::{field}"));
            if let Some(key) = key && let Some(id) = self.module.method(Some(owner), &key)
                && let Some(slot) = self.module.receiver_slot(id, owner) { return Ok(Some(Method { id, ty, slot })) }
            let next = self.a.unfold(self.module, ty)?;
            if next == ty { return Ok(None) }
            ty = next;
        }
    }

    /// Nothing has this name, on the way from `ty` to what it stands for.
    pub(super) fn no_method(&mut self, (x, ty): (E, E), field: &str) -> Box<Error> {
        let n = self.ctx.len();
        if matches!(self.a.get(ty), Sort(_)) {
            let k = self.format_local(x, n);
            return tactics::err(format!("no class of `{k}` has `{field}`"))
        }
        let shown = self.format_local(ty, n);
        let mut names = vec![];
        let mut at = ty;
        while let Global(id, _) = self.a.head_of(at) {
            // It is there, but it takes nothing that the value could be.
            if let Some(of) = self.module.declared_name(id) && let key = format!("{of}::{field}") && self.module.method(Some(id), &key).is_some() {
                return tactics::err(format!("`{key}` takes no `{of}`, so it can't follow a dot. Write `{key}(…)`"))
            }
            if let Some(name) = self.module.declared_name(id) && !self.module.observations.contains_key(&id) { names.push(format!("`{name}::{field}`")); }
            match self.a.unfold(self.module, at) { Ok(next) if next != at => at = next, _ => break }
        }
        let mut text = format!("`{shown}` has no `{field}`");
        if !names.is_empty() { text.push_str(&format!(", and there is no {}", names.join(" or "))); }
        // A relation of a class: its laws are in the class.
        let (head, args) = self.a.head_args(at);
        if let Global(id, _) = head && self.module.observations.contains_key(&id) && let Some(&carrier) = args.first()
            && matches!(self.a.get(carrier), Var(_)) && matches!(self.bound_receiver(carrier, field), Ok(Some(_)))
        {
            let (k, x) = (self.format_local(carrier, n), self.format_local(x, n));
            text = format!("`{shown}` has no `{field}`. It is a law of the class: `{k}.{field}({x})`");
        }
        tactics::err(text)
    }
}
