//! Character, string and byte literals, as ordinary constructor terms of the
//! library's `Char`, `String` and `BitVec(8)`.
use super::*;
use std::collections::BTreeMap;

/// The scalar values a literal stands for. The lexer has checked escapes in
/// characters, but in a string it only looks for the closing quote.
fn scalars(text: &str, bytes: bool) -> Result<Vec<u32>> {
    let mut out = vec![];
    let mut rest = text.chars();
    while let Some(c) = rest.next() {
        let value = if c != '\\' { c as u32 } else {
            match rest.next() {
                Some('n') => 10, Some('r') => 13, Some('t') => 9, Some('0') => 0,
                Some(c @ ('\\' | '\'' | '"')) => c as u32,
                Some('x') => {
                    let digits: String = rest.by_ref().take(2).collect();
                    ensure(digits.len() == 2 && digits.bytes().all(|b| b.is_ascii_hexdigit()),
                        "`\\x` needs two hexadecimal digits")?;
                    let value = u32::from_str_radix(&digits, 16).unwrap();
                    ensure(bytes || value < 128, "`\\x` above 7F is a byte and not a character: write `\\u{..}`")?;
                    value
                }
                Some('u') if !bytes => {
                    let digits = rest.as_str().strip_prefix('{').and_then(|s| s.split_once('}'));
                    let (digits, after) = digits.ok_or("`\\u` needs a code in braces, as in `\\u{e9}`")?;
                    let value = (digits.len() <= 6 && digits.bytes().all(|b| b.is_ascii_hexdigit()))
                        .then(|| u32::from_str_radix(digits, 16).ok()).flatten()
                        .and_then(char::from_u32).ok_or("this code is not a character")?;
                    rest = after.chars();
                    value as u32
                }
                _ => return Err("unknown escape in this literal".into()),
            }
        };
        ensure(!bytes || value < 256 && (c == '\\' || c.is_ascii()),
            "a byte literal holds ASCII characters and `\\x` escapes")?;
        out.push(value);
    }
    Ok(out)
}

impl Elab<'_, '_> {
    pub(super) fn text(&mut self, source: &str, d: usize) -> Result<(E, E)> {
        let bytes = source.starts_with('b');
        let quoted = source.trim_start_matches('b');
        let codes = scalars(&quoted[1..quoted.len() - 1], bytes)?;
        let (element, items) = if bytes { self.bytes(&codes)? } else { self.characters(&codes, d)? };
        if quoted.starts_with('\'') { return Ok((items[0], element)) }
        let list = self.sequence(element, &items, d)?;
        if bytes { return Ok(list) }
        let (string, make) = self.text_type("String", "mk")?;
        Ok((self.a.put(App(make, list.0))?, string))
    }

    /// `b"…"` as a list of what is expected, which can have a name as `u8` has.
    pub(super) fn bytes_of(&mut self, source: &str, ty: E, d: usize) -> Result<Option<E>> {
        let ty = self.a.whnf(self.module, ty, d)?;
        let (Global(list, _), &[element]) = (self.a.head_of(ty), &self.a.head_args(ty).1[..]) else { return Ok(None) };
        if self.module.known("List") != Some(list) || self.a.unsolved(element)? != 0 { return Ok(None) }
        let (byte, items) = self.bytes(&scalars(&source[2..source.len() - 1], true)?)?;
        if self.a.whnf(self.module, element, d)? != byte { return Ok(None) }
        Ok(Some(self.sequence(element, &items, d)?.0))
    }

    fn text_type(&mut self, name: &str, constructor: &str) -> Result<(E, E)> {
        let found = self.module.known(name)
            .and_then(|id| Some((id, self.module.families.get(&id)?.named_constructor(constructor)?)));
        let Some((id, make)) = found else {
            return Err(tactics::err(format!("this literal needs the library's `{name}`: import std::text::string")))
        };
        Ok((self.global(id, None)?.0, self.global(make, None)?.0))
    }

    // A character is a code and a proof in bars that Unicode has it. The proof is
    // that a test comes out true, so it is the same small term for all of them.
    fn characters(&mut self, codes: &[u32], d: usize) -> Result<(E, Vec<E>)> {
        let (char, make) = self.text_type("Char", "mk")?;
        let id = self.module.known("Char").and_then(|id| self.module.families[&id].named_constructor("mk")).unwrap();
        let ty = self.global(id, None)?.1;
        let Pi(_, valid) = self.a.get(ty) else { return Err("unexpected `Char`".into()) };
        let mut made = BTreeMap::new();
        let mut items = Vec::with_capacity(codes.len());
        for &c in codes {
            if let Some(&x) = made.get(&c) { items.push(x); continue }
            let code = self.a.put(Lit(c.into()))?;
            let rest = self.a.sub(valid, code)?;
            let Pi(goal, _) = self.a.get(rest) else { return Err("unexpected `Char`".into()) };
            let Squash(claim) = self.a.get(goal) else { return Err("unexpected `Char`".into()) };
            let test = self.a.whnf(self.module, claim, d)?;
            let Id(bool, _, yes) = self.a.get(test) else { return Err("unexpected `Char`".into()) };
            let proof = self.a.put(Refl(bool, yes))?;
            let proof = self.a.put(MkSquash(claim, proof))?;
            let x = self.a.put(App(make, code))?;
            let x = self.a.put(App(x, proof))?;
            made.insert(c, x);
            items.push(x);
        }
        Ok((char, items))
    }

    pub(super) fn bytes(&mut self, codes: &[u32]) -> Result<(E, Vec<E>)> {
        let ids = self.module.known("BitVec").zip(self.module.known("BitVec::of_nat"));
        let (ty, of) = ids.ok_or("a byte literal needs the library's `BitVec`: import std::data::bitvec::core")?;
        let eight = self.a.put(Lit(8))?;
        let ty = self.global(ty, None)?.0;
        let ty = self.a.put(App(ty, eight))?;
        let of = self.global(of, None)?.0;
        let of = self.a.put(App(of, eight))?;
        let mut items = Vec::with_capacity(codes.len());
        for &c in codes {
            let code = self.a.put(Lit(c.into()))?;
            items.push(self.a.put(App(of, code))?);
        }
        Ok((ty, items))
    }

    fn sequence(&mut self, element: E, items: &[E], d: usize) -> Result<(E, E)> {
        let id = self.module.known("List").ok_or("a string literal needs `List`: import std::core")?;
        let family = &self.module.families[&id];
        let (nil, cons) = family.named_constructor("Nil").zip(family.named_constructor("Cons")).ok_or("unexpected `List`")?;
        let level = self.carrier_level(element, d)?;
        let list = self.global(id, Some(vec![level]))?.0;
        let ty = self.a.put(App(list, element))?;
        let nil = self.global(nil, Some(vec![level]))?.0;
        let mut out = self.a.put(App(nil, element))?;
        let cons = self.global(cons, Some(vec![level]))?.0;
        let cons = self.a.put(App(cons, element))?;
        for &x in items.iter().rev() {
            let head = self.a.put(App(cons, x))?;
            out = self.a.put(App(head, out))?;
        }
        Ok((out, ty))
    }
}
