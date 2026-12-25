//! `f"cat: {name}: {why}\n"`, a text with values in it.
//!
//! It is the term that `b"cat: " ++ name ++ b": " ++ why.text ++ b"\n"` gives, so
//! whatever works for that works for it too. The text of a value comes from the
//! instance of `Show` for its type. If that instance is known, its function stands
//! in the term, applied to the value, and the class doesn't.
use super::*;

/// Where the class `Show` is.
pub(super) const HOME: &str = "std::text::show";
const TEXT: &str = "std::world::text";
const LIST: &str = "std::data::list::list";

impl Module {
    /// The library names that `f"…"` uses.
    pub fn format_names() -> impl Iterator<Item = &'static str> { ["Show", "Text", "append", "List::append"].into_iter() }

    /// `List::append`, which was `append`.
    pub(super) fn joins_lists(&self) -> Option<u32> { self.library(LIST, "List::append").or_else(|| self.library(LIST, "append")) }

    /// `List::len`, which was `len`.
    pub(super) fn counts_lists(&self) -> Option<u32> {
        let home = "std::data::store::support";
        self.library(home, "List::len").or_else(|| self.library(home, "len"))
    }

    pub(super) fn show_class(&self) -> Option<u32> { self.library(HOME, "Show") }

    /// Whether an instance that gives a call of this says it with a name, as in
    /// `Error::text(why)`. Another one has the text itself in it, or a `match`. A
    /// goal would be hard to read with that in the place of the value.
    pub(super) fn names_a_text(&self, id: u32) -> bool {
        self.joins_lists() != Some(id) && self.built_by(id).is_none()
    }
}

impl Elab<'_, '_> {
    fn needed(&self, home: &str, name: &str) -> Result<u32> {
        self.module.library(home, name).ok_or_else(|| tactics::err(format!("`f\"…\"` needs `{name}` from `{home}`. Add `import {HOME};`")))
    }

    pub(super) fn formatted(&mut self, values: &[(SymId, Index)], end: SymId, d: usize) -> Result<(E, E)> {
        let text = self.needed(TEXT, "Text")?;
        let text = self.global(text, None)?.0;
        let mut pieces = vec![];
        for &(before, value) in values {
            pieces.extend(self.words(before, text, d)?);
            pieces.push(self.as_text(value, text, d).map_err(|e| e.at(self.ast[value].span))?);
        }
        pieces.extend(self.words(end, text, d)?);
        let Some(mut all) = pieces.pop() else { return Ok((self.bytes_of("b\"\"", text, d)?.ok_or("Text")?, text)) };
        if pieces.is_empty() { return Ok((all, text)) }
        let join = match self.module.joins_lists() { Some(id) => id, None => self.needed(LIST, "List::append")? };
        let list = self.a.whnf(self.module, text, d)?;
        let item = *self.a.head_args(list).1.first().ok_or("Text")?;
        let level = self.carrier_level(item, d)?;
        let levels = self.a.levels.list(vec![level; self.module.arity(join) as usize])?;
        let join = self.a.put(Global(join, levels))?;
        let join = self.a.put(App(join, item))?;
        while let Some(x) = pieces.pop() { all = self.a.apply(join, &[x, all])?; }
        Ok((all, text))
    }

    /// What stands between two values, if there is something.
    fn words(&mut self, piece: SymId, text: E, d: usize) -> Result<Option<E>> {
        let piece = self.ast[piece];
        let words = &piece[if piece.starts_with('f') { 2 } else { 1 }..piece.len() - 1];
        if words.is_empty() { return Ok(None) }
        let words = words.replace("{{", "{").replace("}}", "}");
        self.bytes_of(&format!("b\"{words}\""), text, d)
    }

    /// The instance of `Show` for a type, with its class.
    pub(super) fn has_text(&mut self, ty: E) -> Result<(E, E)> {
        let level = self.carrier_level(ty, 0)?;
        let sort = self.a.put(Sort(level))?;
        let goal = self.library_call(HOME, "Show", &[(ty, sort)], true)?.0;
        Ok((self.algebra_instance(goal)?, goal))
    }

    /// The text of a value.
    fn as_text(&mut self, value: Index, text: E, d: usize) -> Result<E> {
        let (x, ty) = self.infer(value, d + 1)?;
        if self.a.unsolved(ty)? > 0 { self.resolve_known()?; }
        let ty = self.a.zonk(ty)?;
        if self.a.unsolved(ty)? > 0 { return Err(tactics::err("nothing says yet what type this value has, so it can't be shown. Write `(value: Type)`")) }
        // Most of them are texts already.
        if self.a.alike(ty, text)? { return Ok(x) }
        self.needed(HOME, "Show")?;
        let (instance, goal) = self.has_text(ty).map_err(|e| {
            if e.message != instance::NONE && e.message != instance::DEEP { return e }
            let kind = ty;
            let ty = self.format_local(ty, self.ctx.len());
            // Only a type of its own has a name that `generate` could take.
            let own = !ty.contains(|c: char| !c.is_alphanumeric() && !matches!(c, '_' | ':')) && !matches!(&*ty, "Nat" | "ℕ" | "Unit");
            let hint = if matches!(self.a.get(kind), Var(_)) { format!("The type parameter can say that there is one: `<{ty}: Show>`") } else if own { format!("Write `generate show({ty});`, or an instance with the text that you want") } else { "An instance says what its text is".into() };
            tactics::err(format!("this value can't be shown: there is no instance of `Show<{ty}>`. {hint}"))
        })?;
        let (f, _) = self.project(instance, goal, "shown")?;
        let whole = self.a.put(App(f, x))?;
        let open = self.opened(f, d)?;
        let open = self.a.apply(open, &[x])?;
        let open = self.a.beta(open)?;
        Ok(match self.a.head_of(open) {
            Var(_) => open,
            Global(id, _) if self.module.names_a_text(id) => open,
            _ => whole,
        })
    }
}
