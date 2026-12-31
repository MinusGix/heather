use crate::*;
use crate::notation;
use super::*;

impl<'a> Printer<'a> {
    pub(crate) fn shows(&mut self) -> Rc<Vec<Meaning>> {
        if let Some(found) = &self.shows { return found.clone() }
        let mut found = vec![];
        if let Some(class) = self.m.show_class() {
            let key = [instance::Head::Global(class), instance::Head::Any];
            let ids: Vec<_> = self.m.instances.candidates(key.to_vec()).map(|x| x.0).filter(|&id| self.m.knows(id)).collect();
            for id in ids {
                let Some((arity, params, operands, term)) = self.method(id, class, 0) else { continue };
                // `shown := decimal` is `λ n => decimal(n)`.
                let term = if operands == 0 {
                    let (Ok(f), Ok(x)) = (self.a.shift(term, 1), self.a.put(Var(0))) else { continue };
                    let Ok(term) = self.a.put(App(f, x)) else { continue };
                    term
                } else { term };
                if operands <= 1 && let Global(id, _) = self.a.head_of(term) && self.m.names_a_text(id) { found.push(Meaning { symbol: "show", arity, params, operands: 1, term }); }
            }
        }
        // `decimal(w.to_nat())` is a word, and not the number that it stands for.
        let size = |x: &Meaning, a: &Arena| { let (mut n, mut todo) = (0, vec![x.term]); while let Some(x) = todo.pop() { n += 1; todo.extend(a.get(x).children()); } n };
        found.sort_by_cached_key(|x| std::cmp::Reverse(size(x, self.a)));
        let found = Rc::new(found);
        self.shows = Some(found.clone());
        found
    }

    /// The value, where the instance has no function with a name.
    pub(crate) fn shown_value(&self, id: u32, args: &[E]) -> Option<E> {
        let &[_, _, value] = args else { return None };
        self.m.projection(id).is_some_and(|(class, _)| Some(class) == self.m.show_class()).then_some(value)
    }

    /// The value that this is the text of.
    pub(crate) fn whose_text(&mut self, t: E) -> Option<E> {
        if let (Global(id, _), args) = self.a.head_args(t) && let Some(value) = self.shown_value(id, &args) { return Some(value) }
        for x in self.shows().iter() {
            let mut found = vec![None; x.params + 1];
            self.begin_levels(x.arity);
            if self.matches(x.term, t, &mut found) && self.finish_levels() && let Some(given) = found[x.params] { return Some(given) }
        }
        None
    }

    /// `f"cat: {name}"` for `b"cat: " ++ name`. They are the same term. A text before the first
    /// words stays outside, as in `was ++ f"cat: {name}"`.
    pub(crate) fn formatted(&mut self, join: u32, args: &[E]) -> Option<(u8, String)> {
        if self.full || self.max < 16 || self.m.show_class().is_none_or(|id| !self.m.knows(id)) { return None }
        let &[item, x, y] = args else { return None };
        // `Text` has `u8`. A list of `BitVec(8)` is equal to it, but another term.
        let u8 = self.m.library("std::data::bitvec::core", "u8")?;
        let of_text = |a: &Arena, item| matches!(a.get(item), Global(id, _) if id == u8);
        if !of_text(&*self.a, item) { return None }
        let (mut pieces, mut rest) = (vec![x], y);
        while let (Global(id, _), args) = self.a.head_args(rest) && id == join && let [item, x, y] = args[..] && of_text(&*self.a, item) { pieces.push(x); rest = y; }
        pieces.push(rest);
        enum Piece { Words(String), Value(E), Text(E) }
        let mut readable = false;
        let pieces: Vec<_> = pieces.into_iter().map(|x| {
            if let Some(value) = self.whose_text(x) { return Piece::Value(value) }
            let Some(codes) = self.bytes(x) else { return Piece::Text(x) };
            let plain = |c: &u32| (32..127).contains(c);
            if codes.is_empty() || !codes.iter().all(|c| plain(c) || matches!(c, 9 | 10 | 13)) { return Piece::Text(x) }
            readable |= codes.iter().any(plain);
            let text = escaped(&codes, '"', true, usize::MAX);
            Piece::Words(text[1..text.len() - 1].replace('{', "{{").replace('}', "}}"))
        }).collect();
        let from = pieces.iter().position(|p| !matches!(p, Piece::Text(_)))?;
        if !readable || pieces[from..].iter().all(|p| matches!(p, Piece::Words(_))) { return None }
        let (own, left, _) = powers(notation::JOINED);
        let mut before = String::new();
        let mut text = self.write("f\"");
        for (i, piece) in pieces.into_iter().enumerate() {
            match piece {
                Piece::Words(words) => text += &self.write(words),
                Piece::Text(x) if i < from => before += &format!("{} ++ ", self.term(x, left, false)),
                Piece::Value(x) | Piece::Text(x) => {
                    let value = self.term(x, 0, false);
                    if value.contains('\n') { return None }
                    text += &format!("{{{value}}}");
                }
            }
        }
        Some((if from == 0 { ATOM } else { own }, format!("{before}{text}\"")))
    }

    pub(crate) fn character(&self, t: E) -> Option<u32> {
        let args = self.constructed(t, "Char", "mk")?;
        match (self.a.get(*args.first()?), self.a.get(*args.get(1)?)) {
            (Lit(c), MkSquash(..)) => u32::try_from(c).ok(),
            _ => None,
        }
    }

    pub(crate) fn byte(&mut self, t: E) -> Option<u32> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let [width, code] = args[..] else { return None };
        match (self.a.get(width), self.a.get(code)) {
            (Lit(8), Lit(c)) if c < 256 && self.name(id).is_some_and(|n| &*n == "BitVec::of_nat") => Some(c as u32),
            _ => None,
        }
    }

    /// Whether brackets mean this type: it is `List`, and its constructors go by their names.
    pub(crate) fn is_list(&mut self, family: u32) -> bool {
        let f = &self.m.families[&family];
        f.owner == "List" && ["Nil", "Cons"].iter().all(|own| f.named_constructor(own)
            .is_some_and(|id| self.m.spelling(id, own, false) == *own))
    }

    pub(crate) fn list(&mut self, id: u32, args: &[E], known: bool) -> Option<(u8, String)> {
        let family = self.m.built_by(id)?;
        if !self.is_list(family) { return None }
        // Alone it doesn't tell its type, as `Nil<A>` does.
        if let [_] = args { return known.then(|| (ATOM, "[]".into())) }
        let [_, first, mut rest] = args[..] else { return None };
        let mut items = vec![first];
        while let Some([x, tail]) = self.constructed(rest, "List", "Cons").as_deref() { items.push(*x); rest = *tail; }
        let closed = self.constructed(rest, "List", "Nil").is_some();
        let mut parts = vec![];
        for (i, x) in items.into_iter().enumerate() {
            if self.left == 0 || self.max <= 16 && i == 8 { parts.push("…".into()); break }
            parts.push(self.term(x, 0, known || i != 0));
        }
        if !closed { parts.push(format!("..{}", self.term(rest, 0, true))) }
        Some((ATOM, format!("[{}]", parts.join(", "))))
    }

    /// `[A; n]`, where the name `Array` means the one of the library.
    pub(crate) fn array(&mut self, id: u32, args: &[E]) -> Option<(u8, String)> {
        let &[item, length] = args else { return None };
        if self.full || !self.is(id, "std::data::vec::array", "Array") { return None }
        if self.m.spelling(id, "Array", self.scope.iter().any(|x| **x == *"Array")) != "Array" { return None }
        Some((ATOM, format!("[{}; {}]", self.term(item, 0, true), self.term(length, 0, true))))
    }

    // Choices

    pub(crate) fn redex(&mut self, t: E, args: &[E], known: bool) -> (u8, String) {
        let mut head = t;
        while let App(f, _) = self.a.get(head) { head = f; }
        if let Some((value, ty)) = self.a.typed(t) {
            return (ATOM, format!("({}: {})", self.term(value, 0, true), self.term(ty, 0, false)))
        }
        // A statement whose value nothing uses.
        if let (Lam(ty, body), &[value]) = (self.a.get(head), args) && !self.mentions(body, 0) {
            let typed = matches!(self.a.head_of(ty), Global(id, _) if self.m.names_type(id));
            let ann = if typed { format!(": {}", self.term(ty, 0, false)) } else { String::new() };
            let value = self.term(value, 0, typed);
            self.unnamed(None);
            let body = self.term(body, 0, known);
            self.scope.pop();
            return (0, format!("{{ let _{ann} = {value}; {body} }}"));
        }
        // Several of them, as `closed_block` writes them.
        if let (Some((mut lets, value)), 2) = (self.a.block(t), args.len()) {
            let mut out = String::from("{ ");
            while let Some((f, x, rest)) = self.a.a_let(lets) {
                let Lam(ty, _) = self.a.get(f) else { unreachable!() };
                if matches!(self.a.head_of(ty), Global(id, _) if self.m.names_type(id)) {
                    out += &format!("let _: {} = {}; ", self.term(ty, 0, false), self.term(x, 0, true));
                } else {
                    out += &format!("let _ = {}; ", self.term(x, 0, false));
                }
                lets = rest;
            }
            return (0, out + &self.term(value, 0, known) + " }")
        }
        // A record taken apart.
        if let (Global(id, _), of) = self.a.head_args(args[0]) && let Some((family, 0)) = self.m.projection(id)
            && let f = &self.m.families[&family] && f.eta && args.len() == f.projections.len()
            && let Some((&base, params)) = of.split_last() && args.iter().enumerate().all(|(i, &x)| self.kept(family, params, i, x).is_some_and(|x| self.same(x, base)))
        {
            let scrutinee = self.term(base, 1, false);
            let (pattern, body) = self.arm(head, &f.ctors[0], false, known);
            return (0, format!("match {scrutinee} {{ {pattern} => {body} }}"));
        }
        let head = self.lambda(head, false);
        (ATOM, self.applied(format!("({head})"), &args.iter().map(|&x| (x, true)).collect::<Vec<_>>()))
    }

    /// Pattern and body of an arm, from the function that stands for it.
    pub(crate) fn arm(&mut self, minor: E, shape: &nominal::Shape, list: bool, known: bool) -> (String, String) {
        self.case(minor, (&shape.name, list), shape.fields, shape.children.len(), &shape.labels, known)
    }

    pub(crate) fn case(&mut self, mut body: E, (name, list): (&str, bool), fields: usize, results: usize, labels: &[String], known: bool) -> (String, String) {
        let start = self.scope.len();
        let mut binders = vec![];
        while binders.len() < fields + results && let Lam(ty, inner) = self.a.get(body) {
            binders.push((self.hint(body), ty));
            body = inner;
        }
        // A function that takes the parts itself.
        let missing = fields + results - binders.len();
        if missing != 0 {
            let applied = (|| {
                let mut x = self.a.shift(body, missing as u32)?;
                for i in (0..missing).rev() {
                    let v = self.a.put(Var(i as u32))?;
                    x = self.a.put(App(x, v))?;
                }
                Ok::<_, Box<Error>>(x)
            })();
            let Ok(x) = applied else { return (self.write(name), "…".into()) };
            body = x;
            binders.resize(fields + results, (None, E::NAT));
        }
        let mut names = vec![];
        for (i, (hint, ty)) in binders.into_iter().enumerate() {
            let used = self.mentions(body, (fields + results - 1 - i) as u32);
            let label = if i > fields { Some(format!("ih{}", i - fields)) } else if i == fields { Some("ih".into()) }
                else { labels.get(i).filter(|l| *l != "_").cloned() };
            names.push(self.bind(hint.or(label), ty, used));
        }
        let mut pattern = match &names[..fields] {
            [] if list => "[]".into(),
            [x, rest] if list => format!("[{x}, ..{rest}]"),
            [] => self.write(name),
            fields => self.write(name) + &format!("({})", fields.join(", ")),
        };
        if names[fields..].iter().any(|n| n != "_") { pattern += &format!(" with ({})", names[fields..].join(", ")) }
        let body = self.value(body, 0, known);
        self.scope.truncate(start);
        (pattern, body)
    }

    pub(crate) fn chosen(&mut self, scrutinee: E, motive: E, indices: usize, arms: Vec<(String, String)>, rest: &[E]) -> (u8, String) {
        let mut result = motive;
        let mut constant = true;
        for _ in 0..=indices {
            let Lam(_, body) = self.a.get(result) else { constant = false; break };
            constant &= !self.mentions(body, 0);
            result = body;
        }
        for i in 0..indices as u32 { constant &= !self.mentions(result, i + 1); }
        let x = self.term(scrutinee, 1, false);
        let motive = if constant { String::new() } else { format!(" as {}", self.term(motive, 1, false)) };
        let arms: Vec<_> = arms.into_iter().map(|(p, body)| format!("{p} => {body}")).collect();
        let text = format!("match {x}{motive} {{ {} }}", arms.join(", "));
        if rest.is_empty() { return (0, text) }
        (ATOM, self.applied(format!("({text})"), &rest.iter().map(|&x| (x, true)).collect::<Vec<_>>()))
    }

    pub(crate) fn number_match(&mut self, [motive, base, step, x]: [E; 4], known: bool) -> (u8, String) {
        let to_nat = matches!(self.a.get(motive), Lam(_, ty) if self.a.get(ty) == Nat);
        let inner = match self.a.get(step) { Lam(_, f) => match self.a.get(f) { Lam(_, body) => Some(self.a.get(body)), _ => None }, _ => None };
        let stuck = !matches!(self.a.get(x), Zero | Lit(_) | Big(_) | Succ(_));
        if to_nat && stuck && self.a.get(base) == Zero && inner == Some(Var(1)) && self.m.designated(&Binary::Sub).is_none() {
            return (10, format!("{} - 1", self.term(x, 10, true)));
        }
        // Addition, in a file that has no other.
        if to_nat && let Some(Succ(ih)) = inner && self.a.get(ih) == Var(0)
            && self.m.operations().is_none() && self.m.designated(&Binary::Add).is_none()
        {
            return (10, format!("{} + {}", self.term(base, 10, true), self.term(x, 11, true)));
        }
        let arms = vec![(self.write("0"), self.value(base, 0, known)), self.case(step, ("Succ", false), 1, 1, &[], known)];
        self.chosen(x, motive, 0, arms, &[])
    }

    pub(crate) fn recursor(&mut self, id: u32, args: &[E], known: bool) -> Option<(u8, String)> {
        let family = *self.m.recursors.get(&id)?;
        let f = self.m.families.get(&family)?;
        if f.co || f.members != 1 { return None }
        let motive = f.params.len();
        let scrutinee = motive + 1 + f.ctors.len() + f.indices;
        let &x = args.get(scrutinee)?;
        let (minors, rest) = (&args[motive + 1..=motive + f.ctors.len()], &args[scrutinee + 1..]);
        if let [a, b] = &f.ctors[..] && a.fields + b.fields == 0 && [&*a.name, &*b.name].iter().all(|n| ["true", "false", "True", "False"].contains(n)) {
            let first = ["true", "True"].contains(&&*a.name);
            let arms = if first { [minors[0], minors[1]] } else { [minors[1], minors[0]] };
            if let Some(found) = self.conditional(x, args[motive], arms, rest, known) { return Some(found) }
        }
        let list = self.is_list(family);
        let arms = minors.iter().zip(&f.ctors).map(|(&minor, shape)| self.arm(minor, shape, list, known)).collect();
        Some(self.chosen(x, args[motive], f.indices, arms, rest))
    }

    pub(crate) fn conditional(&mut self, bit: E, motive: E, [yes, no]: [E; 2], rest: &[E], known: bool) -> Option<(u8, String)> {
        let Lam(_, goal) = self.a.get(motive) else { return None };
        let (arms, facts, rest) = if !self.mentions(goal, 0) { ([yes, no], false, rest) } else {
            // Each arm takes a proof of what the condition said.
            let (Pi(says, goal), [refl, rest @ ..]) = (self.a.get(goal), rest) else { return None };
            if self.mentions(goal, 0) || self.mentions(goal, 1) || !matches!(self.a.get(says), Id(..)) || !matches!(self.a.get(*refl), Refl(..)) { return None }
            let (Lam(_, yes), Lam(_, no)) = (self.a.get(yes), self.a.get(no)) else { return None };
            ([yes, no], true, rest)
        };
        let condition = self.condition(bit, 1);
        let mut name = None;
        if facts {
            let used = arms.iter().any(|&x| self.mentions(x, 0));
            let h = self.bind(used.then(|| "h".into()), E::NAT, used);
            name = used.then_some(h);
            self.tested.push(self.scope.len() - 1);
        }
        let yes = self.term(arms[0], 0, known);
        let no = self.term(arms[1], 0, true);
        if facts {
            self.tested.pop();
            self.scope.pop();
        }
        let capture = name.map_or(String::new(), |h| format!("{h}: "));
        let no = if no.starts_with("if ") { no } else { format!("{{ {no} }}") };
        let text = format!("if {capture}{condition} {{ {yes} }} else {no}");
        if rest.is_empty() { return Some((0, text)) }
        Some((ATOM, self.applied(format!("({text})"), &rest.iter().map(|&x| (x, true)).collect::<Vec<_>>())))
    }

    /// The test of an `if`. A proposition there stands for its decided bit.
    pub(crate) fn condition(&mut self, bit: E, level: u8) -> String {
        let (own, text) = if let Some((op @ ("!" | "&&" | "||"), args)) = self.operation(bit) && self.m.operator(op).is_none() {
            match args[..] {
                [x] => {
                    if let Some(claim) = self.claim(x) && let Id(carrier, x, y) = self.a.get(claim) { self.equation(carrier, x, y, "!=") }
                    else { (PREFIX, format!("!{}", self.condition(x, PREFIX))) }
                }
                [x, y] => {
                    let (own, l, r) = powers(op);
                    (own, format!("{} {op} {}", self.condition(x, l), self.condition(y, r)))
                }
                _ => unreachable!(),
            }
        } else if let Some(claim) = self.claim(bit) {
            if let Some((op, [x, y])) = self.compared(claim) {
                let number = self.is_number(x);
                let text = format!("{} {op} {}", self.term(x, COMPARE + 1, number), self.term(y, COMPARE + 1, !number));
                return if COMPARE < level { format!("({text})") } else { text }
            }
            // `n < k` is another name for `Succ(n) <= k`.
            let (head, args) = self.a.head_args(claim);
            if let Global(id, _) = head && self.m.arith_op(id) == Some("<=") && self.m.designated(&Binary::Lt).is_none()
                && let Succ(x) = self.a.get(args[0])
            {
                (COMPARE, format!("{} < {}", self.term(x, COMPARE + 1, true), self.term(args[1], COMPARE + 1, true)))
            } else { return self.value(claim, level, false) }
        } else { return self.term(bit, level, false) };
        if own < level { format!("({text})") } else { text }
    }

    /// Whether this is the field `bit` of `Decide`.
    pub(crate) fn is_answer(&self, id: u32) -> bool {
        self.m.projection(id).is_some_and(|(class, field)| {
            Some(class) == self.m.library("std::core::bool", "Decide") && self.m.families[&class].projections[field] == "bit"
        })
    }

    // Find the instance that answers with this bit, and what it decides.
    pub(crate) fn claim(&mut self, bit: E) -> Option<E> {
        let m = self.m;
        if let (Global(id, _), args) = self.a.head_args(bit) && let [claim, _] = args[..] && self.is_answer(id) { return Some(claim) }
        if !matches!(self.a.head_of(bit), Global(..)) { return None }
        let class = *self.decide.get_or_insert_with(|| m.library("std::core::bool", "Decide").filter(|id| m.families.get(id).is_some_and(|f| f.class)));
        let ids: Vec<_> = m.instances.candidates(vec![instance::Head::Global(class?), instance::Head::Any]).map(|x| x.0).filter(|&id| m.knows(id)).collect();
        for id in ids {
            let Some(&Some(body)) = m.definitions.get(id as usize) else { continue };
            let ty = m.arena().decl_type(id).ok()?;
            let arity = m.arity(id);
            let Some(ls) = self.pattern_levels(arity) else { continue };
            let mut body = self.a.import_raw(m, body, ls, 0).ok()?;
            let mut result = self.a.import_raw(m, ty, ls, 0).ok()?;
            let mut params = 0;
            while let (Lam(_, inner), Pi(_, rest)) = (self.a.get(body), self.a.get(result)) { (body, result) = (inner, rest); params += 1; }
            let (Global(ctor, _), fields) = self.a.head_args(body) else { continue };
            let [.., _, pattern, _] = fields[..] else { continue };
            // One for every `Bool`, or for a constant, says nothing about this one.
            let constant = matches!(self.a.head_of(pattern), Global(id, _) if m.built_by(id).is_some());
            if m.built_by(ctor) != class || constant || matches!(self.a.get(pattern), Var(_)) { continue }
            let mut found = vec![None; params];
            self.begin_levels(arity);
            if !self.matches(pattern, bit, &mut found) || !self.finish_levels() { continue }
            let Some(found) = found.into_iter().collect::<Option<Vec<_>>>() else { continue };
            if arity > 0 {
                let matched = self.level_found.iter().map(|l| self.a.levels.put(l.clone().unwrap_or_else(k::LevelExpr::zero))).collect::<Result<Vec<_>>>().ok()?;
                let matched_ls = self.a.levels.list(matched).ok()?;
                result = self.a.import(m, ty, matched_ls, 0).ok()?;
                for _ in 0..params {
                    let Pi(_, rest) = self.a.get(result) else { break };
                    result = rest;
                }
            }
            let App(_, claim) = self.a.get(result) else { continue };
            return self.a.instantiate_domain(claim, &found).ok();
        }
        None
    }

    pub(crate) fn begin_levels(&mut self, arity: u16) {
        self.level_found.clear();
        self.level_found.resize(arity as usize, None);
        self.level_checks.clear();
    }

    fn match_level(&mut self, pat_id: u32, term_id: u32) -> bool {
        let pat = self.a.levels.expr(pat_id).clone();
        let Ok(term) = self.a.levels.resolve(term_id) else { return false };
        if pat.const_only() {
            return term == pat;
        }
        if pat.floor() == 0 && let &[(p, k)] = pat.offsets() && (p as usize) < self.level_found.len() {
            let candidate = if k == 0 {
                Some(term.clone())
            } else if term.const_only() && term.floor() >= k {
                Some(k::LevelExpr::constant(term.floor() - k))
            } else if term.floor() == 0 && let &[(q, m)] = term.offsets() && m >= k {
                k::LevelExpr::param(q).add(m - k).ok()
            } else {
                None
            };
            if let Some(val) = candidate {
                return match &self.level_found[p as usize] {
                    Some(old) => *old == val,
                    None => { self.level_found[p as usize] = Some(val); true }
                };
            }
        }
        self.level_checks.push((pat, term));
        true
    }

    fn match_level_lists(&mut self, pat_ls: u32, term_ls: u32) -> bool {
        let n = self.a.levels.args(pat_ls).len();
        if n != self.a.levels.args(term_ls).len() { return false }
        for i in 0..n {
            let (p, t) = (self.a.levels.args(pat_ls)[i], self.a.levels.args(term_ls)[i]);
            if !self.match_level(p, t) { return false }
        }
        true
    }

    pub(crate) fn finish_levels(&self) -> bool {
        self.level_checks.iter().all(|(pat, term)| {
            let mut out = k::LevelExpr::constant(pat.floor());
            for &(p, k) in pat.offsets() {
                let Some(Some(bound)) = self.level_found.get(p as usize) else { return false };
                let Ok(part) = (if k == 0 { Ok(bound.clone()) } else { bound.add(k) }) else { return false };
                out = out.max(&part);
            }
            out == *term
        })
    }

    pub(crate) fn matches(&mut self, pattern: E, t: E, found: &mut [Option<E>]) -> bool {
        self.halves.clear();
        self.matches_part(pattern, t, found) && self.join_halves(found, false)
    }

    /// The proposition of `Squash::recover` up to its proof.
    pub(crate) fn recovered(&self, f: E) -> Option<E> {
        match self.a.head_args(f) {
            (Global(id, _), args) if let [prop, _] = args[..] && Some(id) == self.m.library("std::core::bool", "Squash::recover") => Some(prop),
            _ => None,
        }
    }

    pub(crate) fn matches_part(&mut self, pattern: E, t: E, found: &mut [Option<E>]) -> bool {
        match (self.a.get(pattern), self.a.get(t)) {
            (Var(i), _) => {
                let i = found.len() - 1 - i as usize;
                match found[i] {
                    Some(old) => self.same(old, t),
                    None => { found[i] = Some(t); true }
                }
            }
            // Half of a place in a matrix.
            (App(f, x), _) if let Var(i) = self.a.get(x) && let (Global(id, _), of) = self.a.head_args(f) && let [a, b] = of[..]
                && let Some((family, half)) = self.m.projection(id) && Some(family) == self.m.library(PAIR, "Pair") => {
                let at = found.len() - 1 - i as usize;
                match self.halves.iter().find(|h| (h.0, h.1) == (at, half)) {
                    Some(&(.., old)) => self.same(old, t),
                    None => { self.halves.push((at, half, [a, b], t)); true }
                }
            }
            // The place of an index, whatever says what it counts.
            (App(f, x), _) if let Var(i) = self.a.get(x) && let (Global(id, _), of) = self.a.head_args(f)
                && let [_, of] = of[..] && let Var(_) = self.a.get(of)
                && self.m.projection(id).is_some_and(|(class, _)| Some(class) == self.m.library(operators::HOME, "Operator::Position")) => {
                let i = found.len() - 1 - i as usize;
                match found[i] {
                    Some(old) => self.same(old, t),
                    None => { found[i] = Some(t); true }
                }
            }
            // Any proof in bars is as good as another, and so is one that comes out of them.
            (App(f, x), App(g, y)) if self.a.call_takes_bars(self.m, f) => {
                let head_ok = match (self.recovered(f), self.recovered(g)) {
                    (Some(p), Some(q)) => self.matches_part(p, q, found),
                    _ => self.matches_part(f, g, found),
                };
                if !head_ok { return false }
                let before = found.to_vec();
                let before_levels = self.level_found.clone();
                let before_checks = self.level_checks.len();
                if !self.matches_part(x, y, found) {
                    found.copy_from_slice(&before);
                    self.level_found = before_levels;
                    self.level_checks.truncate(before_checks);
                }
                true
            }
            (App(f, x), App(g, y)) => self.matches_part(f, g, found) && self.matches_part(x, y, found),
            (Succ(x), Succ(y)) => self.matches_part(x, y, found),
            (Global(i, l1), Global(j, l2)) => i == j && self.match_level_lists(l1, l2),
            (Sort(l1), Sort(l2)) => self.match_level(l1, l2),
            (x, y) => self.a.is_closed(pattern) && x == y,
        }
    }
}

/// A literal between quotes. After `most` characters it stops, visibly.
pub(super) fn escaped(codes: &[u32], quote: char, bytes: bool, most: usize) -> String {
    let mut text = String::from(quote);
    for &c in codes.iter().take(most) {
        match char::from_u32(c).filter(|_| !bytes || c < 128) {
            Some('\n') => text += "\\n",
            Some('\r') => text += "\\r",
            Some('\t') => text += "\\t",
            Some('\0') => text += "\\0",
            Some('\\') => text += "\\\\",
            Some(c) if c == quote => { text.push('\\'); text.push(c) }
            Some(c) if !c.is_control() => text.push(c),
            _ if c < 128 || bytes => text += &format!("\\x{c:02x}"),
            _ => text += &format!("\\u{{{c:x}}}"),
        }
    }
    text.push(quote);
    if codes.len() > most { text += " ++ …" }
    text
}

