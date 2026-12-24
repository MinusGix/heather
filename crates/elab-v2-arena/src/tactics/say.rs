//! A goal that says what its refusal says: `OrSay(P, why)` is `P`, and `why` is a value
//! that the library works out from the arguments of the call (`std::tactic::say`).
use super::{Elab, Result, err};
use crate::E;
use crate::solve::Node::*;

const HOME: &str = "std::tactic::say";
/// How many parts a message has at most, and how many letters a string.
const MOST: usize = 4096;

impl Elab<'_, '_> {
    /// `P` and `why`, for a goal that is `OrSay(P, why)`.
    pub(crate) fn or_say(&mut self, goal: E) -> Result<Option<(E, E)>> {
        let Some(id) = self.module.library(HOME, "OrSay") else { return Ok(None) };
        let goal = self.a.beta(goal)?;
        let (Global(head, _), args) = self.a.head_args(goal) else { return Ok(None) };
        let &[_, goal, why] = &args[..] else { return Ok(None) };
        Ok((head == id).then_some((goal, why)))
    }

    /// The text of a message, or nothing if it can't be worked out.
    pub(crate) fn said(&mut self, why: E) -> Option<String> {
        let mut text = String::new();
        self.say(why, &mut text, &mut 0, 0).ok()?;
        (!text.is_empty()).then_some(text)
    }

    fn say(&mut self, written: E, text: &mut String, parts: &mut usize, d: usize) -> Result<()> {
        self.a.tick(d)?;
        *parts += 1;
        if *parts > MOST { return Err(err("the message is too long")) }
        let x = self.value_of(written)?;
        if let Pair(_, a, b) = self.a.get(x) {
            self.say(a, text, parts, d + 1)?;
            return self.say(b, text, parts, d + 1)
        }
        if let Some(n) = self.number_of(x)? { *text += &n; return Ok(()) }
        let (Global(id, _), args) = self.a.head_args(x) else { return self.show(written, text) };
        let m = self.module;
        let made = |family: Option<u32>, name: &str| family.and_then(|f| m.families.get(&f)?.named_constructor(name)) == Some(id);
        let part = m.library(HOME, "Part");
        match args[..] {
            [chars] if made(m.known("String"), "mk") => {
                for c in self.entries(chars)? {
                    let c = self.value_of(c)?;
                    let code = self.a.head_args(c).1.first().copied().ok_or("a character has a code")?;
                    let code = self.number_of(code)?.and_then(|n| n.parse().ok()).and_then(char::from_u32);
                    text.push(code.ok_or("a character has a code")?);
                }
                Ok(())
            }
            [_, _, a, b] if made(m.known("Pair"), "mk") => { self.say(a, text, parts, d + 1)?; self.say(b, text, parts, d + 1) }
            [_] | [_, _, _] if made(m.known("List"), "Nil") || made(m.known("List"), "Cons") => {
                for x in self.entries(x)? { self.say(x, text, parts, d + 1)?; }
                Ok(())
            }
            [_, x] if ["text", "number", "term"].iter().any(|name| made(part, name)) => self.say(x, text, parts, d + 1),
            [_, list, i] if made(part, "entry") => {
                let entries = self.entries(list)?;
                let i: Option<usize> = self.number_of(i)?.and_then(|n| n.parse().ok());
                let entry = *i.and_then(|i| entries.get(i)).ok_or("the list has no such entry")?;
                self.show(entry, text)
            }
            _ => self.show(written, text),
        }
    }

    /// A term as it was written, in parentheses if something can stand beside it.
    fn show(&mut self, x: E, text: &mut String) -> Result<()> {
        let x = self.a.beta(x)?;
        let shown = self.format_local(x, self.ctx.len());
        *text += &beside(shown);
        Ok(())
    }

    /// What is outside, once it is worked out. The kernel does that much faster.
    fn value_of(&mut self, x: E) -> Result<E> {
        match self.in_kernel(|el| el.a.ask_head(el.module, x))? {
            Some(x) => Ok(x),
            None => self.a.whnf(self.module, x, 0),
        }
    }

    fn entries(&mut self, mut list: E) -> Result<Vec<E>> {
        let mut found = vec![];
        while found.len() < MOST {
            list = self.value_of(list)?;
            let &[_, x, rest] = &self.a.head_args(list).1[..] else { return Ok(found) };
            found.push(x);
            list = rest;
        }
        Err(err("the message is too long"))
    }

    /// The digits of a number that is one.
    fn number_of(&mut self, mut x: E) -> Result<Option<String>> {
        for n in 0..MOST {
            x = self.value_of(x)?;
            match self.a.get(x) {
                Succ(k) => x = k,
                Zero => return Ok(Some(n.to_string())),
                Lit(k) => return Ok(Some((u128::from(k) + n as u128).to_string())),
                _ => return Ok(None),
            }
        }
        Ok(None)
    }
}

/// The text of a term, in parentheses if another could be read into it.
pub(super) fn beside(text: String) -> String {
    let mut inside = 0;
    let open = text.chars().any(|c| {
        match c { '(' | '[' | '{' => inside += 1, ')' | ']' | '}' => inside -= 1, _ => {} }
        c == ' ' && inside == 0
    });
    if open { format!("({text})") } else { text }
}
