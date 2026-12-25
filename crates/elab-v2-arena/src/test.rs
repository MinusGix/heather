//! `test gcd(1071, 462) = 21;`, a theorem without a name that Heather proves by
//! computing. An equation is `Refl()`, `P ∧ Q` is both of its parts, and anything
//! else is `by decide`. When it fails, the message has both values and the place
//! where they differ.
use super::*;
use solve::Node as S;

/// How many parts of a value a message looks at.
const PARTS: u32 = 4_000;

/// What is known about two values that aren't the same.
enum Unlike {
    /// The place in both, as in `.names[2]`, and what is there.
    At(String, Differs),
    /// Something in them can't be computed, such as a parameter of the test.
    Unknown,
}

enum Differs { Values(E, E), Ends { left: bool, more: E } }

impl Unlike {
    fn within(self, place: &str) -> Self {
        match self { Self::At(rest, what) => Self::At(format!("{place}{rest}"), what), Self::Unknown => Self::Unknown }
    }
}

impl Elab<'_, '_> {
    /// Whether this is what the parser writes for the proof that a test doesn't have.
    pub(super) fn computes(&self, h: Index) -> bool { matches!(&self.ast[h].kind, X::Path(p) if self.ast[p[0].kind] == s::COMPUTES) }

    /// Prove what a `test` says. `args` are its two proofs and its claim.
    pub(super) fn by_computing(&mut self, args: &[s::Node<s::Arg>], t: E, d: usize) -> Result<E> {
        let [refl, decide, claim] = args else { return Err("the proofs of a test".into()) };
        self.test_part([refl, decide].map(|a| a.kind.value), claim.kind.value, t, d)
    }

    fn test_part(&mut self, proofs: [Index; 2], claim: Index, t: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let claim = strip_wrappers(self.ast, claim);
        let goal = self.a.whnf(self.module, t, d)?;
        if let (Global(id, ls), params) = self.a.head_args(goal) && let &[p, q] = &params[..]
            && self.module.known("And") == Some(id) && let Some(family) = self.module.families.get(&id) {
            let ctor = family.constructor()?;
            let parts = if let X::Binary(s::Binary::Conj, l, r) = self.ast[claim].kind { [l, r] } else { [claim; 2] };
            let left = self.test_part(proofs, parts[0], p, d + 1)?;
            let right = self.test_part(proofs, parts[1], q, d + 1)?;
            let head = self.a.put(Global(ctor, ls))?;
            return self.a.apply(head, &[p, q, left, right])
        }
        let at = self.ast[claim].span;
        if let Id(_, x, y) = self.a.get(goal) {
            if self.module.explaining && let Some(e) = self.failed_test(x, y, d)? { return Err(e.at(at)) }
            return self.check(proofs[0], goal, d + 1)
        }
        self.check(proofs[1], t, d + 1).map_err(|mut e| { e.span = at; e })
    }

    /// The message for an equation that computing doesn't prove.
    #[cold]
    fn failed_test(&mut self, x: E, y: E, d: usize) -> Result<Option<Box<Error>>> {
        if self.tried(|el| el.equate(x, y))?.is_ok() { return Ok(None) }
        let unlike = self.unlike(x, y, d, &mut PARTS.clone())?;
        let [left, right] = [x, y].map(|side| self.said_in_full(side, d));
        let values = format!("\n left: {left}\nright: {right}");
        let text = match unlike {
            // `p(3)` stands for `p(3) = true`.
            Some(Unlike::At(place, _)) if place.is_empty() && right == "true" => format!("this test fails: {} is false", self.format_local(x, self.ctx.len())),
            Some(Unlike::At(place, what)) => {
                let what = match what {
                    _ if place.is_empty() => String::new(),
                    Differs::Values(l, r) => {
                        let [l, r] = [l, r].map(|t| self.said_in_full(t, d));
                        format!("\nthey differ at `{place}`: {l} and {r}")
                    }
                    Differs::Ends { left, more } => {
                        let (short, long) = if left { ("left", "right") } else { ("right", "left") };
                        format!("\nthey differ at `{place}`: the {short} one ends, and the {long} one goes on with {}", self.said_in_full(more, d))
                    }
                };
                format!("this test fails{values}{what}")
            }
            Some(Unlike::Unknown) | None => format!("computing doesn't prove this test. Give it a proof, as in `test n + 0 = n {{ by omega }}`{values}"),
        };
        // `explain` keeps what is `shown`, and says otherwise that the kernel refused it.
        let mut e = tactics::err("this test fails");
        e.shown = Some(text.into());
        Ok(Some(e))
    }

    /// A value as text. The other side says of which type it is, so `[]` is enough
    /// for an empty list, and `7` for a word.
    fn said_in_full(&mut self, t: E, d: usize) -> String {
        let value = self.in_full(t, d, &mut PARTS.clone());
        let text = self.format_local(value, self.ctx.len());
        if let (Global(id, _), args) = self.a.head_args(value) {
            let owner = self.module.built_by(id).map(|family| &self.module.families[&family]);
            if args.len() == 1 && owner.is_some_and(|f| f.owner == "List") { return "[]".into() }
            if let Some(number) = text.strip_prefix("BitVec::ofNat<").and_then(|rest| rest.split_once(">(")?.1.strip_suffix(')')) { return number.into() }
        }
        text
    }

    /// Where two values differ, or nothing if they are the same.
    fn unlike(&mut self, x: E, y: E, d: usize, left: &mut u32) -> Result<Option<Unlike>> {
        if x == y { return Ok(None) }
        if *left == 0 { return Ok(Some(Unlike::Unknown)) }
        *left -= 1;
        let differ = Ok(Some(Unlike::At(String::new(), Differs::Values(x, y))));
        match [x, y].map(|t| self.number_in(t, d)) {
            [Some(a), Some(b)] => return if a == b { Ok(None) } else { differ },
            [None, None] => {}
            _ => return Ok(Some(Unlike::Unknown)),
        }
        let [a, b] = [self.a.whnf(self.module, x, d)?, self.a.whnf(self.module, y, d)?];
        let ((Global(f, _), xs), (Global(g, _), ys)) = (self.a.head_args(a), self.a.head_args(b)) else { return self.maybe(x, y) };
        let (Some(family), Some(other)) = (self.module.built_by(f), self.module.built_by(g)) else { return self.maybe(x, y) };
        if family != other || xs.len() < self.module.families[&family].params.len() { return self.maybe(x, y) }
        let family = &self.module.families[&family];
        let (params, projections, list) = (family.params.len(), family.projections.clone(), family.owner == "List");
        if list {
            // One place after the other, since a list can be longer than calls can be deep.
            return self.unlike_lists((f, xs), (g, ys), params, d, left)
        }
        if f != g { return differ }
        // A word is a number with a proof, and the number is what a reader knows.
        let texts = [x, y].map(|t| { let v = self.in_full(t, d, &mut 8); self.format_local(v, self.ctx.len()) });
        if texts.iter().all(|t| t.ends_with(|c: char| c.is_ascii_digit() || c == '\'')) && texts[0] != texts[1] { return differ }
        let mut unknown = false;
        for (i, (&x, &y)) in xs[params..].iter().zip(&ys[params..]).enumerate() {
            match self.unlike(x, y, d, left)? {
                None => {}
                Some(Unlike::Unknown) => unknown = true,
                Some(found) => return Ok(Some(match projections.get(i) {
                    Some(name) => found.within(&format!(".{name}")),
                    // `Some(3)` and `Some(4)` say it themselves.
                    None => Unlike::At(String::new(), Differs::Values(a, b)),
                })),
            }
        }
        Ok(unknown.then_some(Unlike::Unknown))
    }

    fn unlike_lists(&mut self, (mut f, mut xs): (u32, Vec<E>), (mut g, mut ys): (u32, Vec<E>), params: usize, d: usize, left: &mut u32) -> Result<Option<Unlike>> {
        let mut unknown = false;
        for n in 0.. {
            if f != g {
                let (ends, more) = if xs.len() > params { (false, xs[params]) } else { (true, ys[params]) };
                let found = Unlike::At(format!("[{n}]"), Differs::Ends { left: ends, more });
                return Ok(Some(if unknown { Unlike::Unknown } else { found }))
            }
            if xs.len() == params { break }
            match self.unlike(xs[params], ys[params], d, left)? {
                None => {}
                Some(Unlike::Unknown) => unknown = true,
                Some(found) => return Ok(Some(found.within(&format!("[{n}]")))),
            }
            let [a, b] = [self.a.whnf(self.module, xs[params + 1], d)?, self.a.whnf(self.module, ys[params + 1], d)?];
            let (Global(a, _), next) = self.a.head_args(a) else { return Ok(Some(Unlike::Unknown)) };
            let (Global(b, _), other) = self.a.head_args(b) else { return Ok(Some(Unlike::Unknown)) };
            if self.module.built_by(a).is_none() || self.module.built_by(b).is_none() { return Ok(Some(Unlike::Unknown)) }
            (f, xs, g, ys) = (a, next, b, other);
        }
        Ok(unknown.then_some(Unlike::Unknown))
    }

    /// Terms that don't compute to a value can still be the same.
    fn maybe(&mut self, x: E, y: E) -> Result<Option<Unlike>> {
        Ok(if self.tried(|el| el.equate(x, y))?.is_ok() { None } else { Some(Unlike::Unknown) })
    }

    /// A word as the number that it is, since it computes to its bits.
    fn word(&mut self, w: E, family: S, d: usize) -> Result<Option<E>> {
        let (mut value, mut width, mut rest) = (vec![], 0usize, w);
        while let &[_, bit, tail] = &self.a.head_args(rest).1[..] {
            let bit = self.a.whnf(self.module, bit, d)?;
            let Global(bit, _) = self.a.get(bit) else { return Ok(None) };
            let Some(bool) = self.module.built_by(bit) else { return Ok(None) };
            if width % 64 == 0 { value.push(0) }
            if bit == self.module.families[&bool].two_valued(true) { *value.last_mut().unwrap() |= 1u64 << (width % 64); }
            (width, rest) = (width + 1, self.a.whnf(self.module, tail, d)?);
        }
        if !matches!(self.a.head_args(rest), (Global(end, _), args) if args.is_empty() && self.module.built_by(end).is_some()) { return Ok(None) }
        while value.last() == Some(&0) { value.pop(); }
        let (family, width) = (self.a.put(family)?, self.a.put(S::Lit(width as u64))?);
        let ty = self.a.put(App(family, width))?;
        self.literal_of(&k1_arena::nat::decimal(&value), ty, d)
    }

    /// The term with all that computes in it computed, for a message. What
    /// doesn't compute stays as it was written.
    fn in_full(&mut self, t: E, d: usize, left: &mut u32) -> E { self.try_in_full(t, d, left).unwrap_or(t) }

    fn try_in_full(&mut self, t: E, d: usize, left: &mut u32) -> Result<E> {
        self.a.tick(d)?;
        if *left == 0 { return Ok(t) }
        *left -= 1;
        let w = self.a.whnf(self.module, t, d)?;
        if let Some(n) = self.number_in(w, d) {
            let n = literal(&n).and_then(|n| self.a.number(n))?;
            return self.a.put(n)
        }
        let (Global(ctor, ls), args) = self.a.head_args(w) else { return Ok(t) };
        let Some(family) = self.module.built_by(ctor) else { return Ok(t) };
        if self.module.families[&family].owner == "BitVec" { return Ok(self.word(w, Global(family, ls), d)?.unwrap_or(t)) }
        let params = self.module.families[&family].params.len();
        let Some((given, fields)) = args.split_at_checked(params) else { return Ok(t) };
        let mut rest = self.a.fields(self.module, ctor, ls, given)?;
        let head = self.a.put(Global(ctor, ls))?;
        let mut x = self.a.apply(head, given)?;
        for &field in fields {
            rest = self.a.whnf(self.module, rest, d)?;
            let Pi(dom, cod) = self.a.get(rest) else { return Ok(t) };
            let ty = self.a.whnf(self.module, dom, d)?;
            // A proof or a function has no value that a reader could compare.
            let shown = match self.a.head_args(ty).0 { S::Nat => true, Global(id, _) => self.module.families.contains_key(&id), _ => false };
            let field = if shown { self.in_full(field, d + 1, left) } else { field };
            x = self.a.put(App(x, field))?;
            rest = self.a.supply(self.module, cod, field)?;
        }
        Ok(x)
    }
}
