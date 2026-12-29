use crate::*;
use super::*;
use super::format_str::escaped;

impl<'a> Printer<'a> {
    /// The operator that a term applies, if writing it gives this term again.
    pub(crate) fn operation(&mut self, t: E) -> Option<(&'static str, Vec<E>)> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let m = self.m;
        let plain = |op: Binary| m.designated(&op).is_none();
        if let [x, y] = args[..] {
            let found = if let Some(op) = m.arith_op(id) {
                let kind = match op { "+" => Binary::Add, "*" => Binary::Mul, "<=" => Binary::Le, _ => Binary::Lt };
                plain(kind).then_some(op)
            } else if self.is(id, "std::num::nat", "sub") && plain(Binary::Sub) && !matches!(self.a.get(y), Lit(1)) {
                Some("-")
            } else if self.is(id, "std::num::nat", "Divides") || self.is(id, "std::num::int", "Int::Divides") {
                Some("∣")
            } else if self.is(id, "std::core::bool", "Bool::and") && plain(Binary::And) {
                Some("&&")
            } else if self.is(id, "std::core::bool", "Bool::or") && plain(Binary::Or) {
                Some("||")
            } else { None };
            if let Some(op) = found { return Some((op, vec![x, y])) }
        }
        if let [x] = args[..] && self.is(id, "std::core::bool", "Bool::not") && m.operator("!").is_none() { return Some(("!", vec![x])) }
        if let [x, y] = args[..] && let Some(op) = [("div", "/", Binary::Div), ("mod", "%", Binary::Rem)].into_iter()
            .find(|x| self.is(id, "std::num::nat", x.0) && plain(x.2)) {
            return Some((op.1, vec![x, y]))
        }
        if let Some((op, given)) = self.meant(t) && !matches!(op, "count" | "[]" | LITERAL) {
            let kind = match op {
                "+" => Some(Binary::Add), "-" if given.len() == 2 => Some(Binary::Sub), "*" => Some(Binary::Mul),
                "/" => Some(Binary::Div), "%" => Some(Binary::Rem), "<" => Some(Binary::Lt), "<=" => Some(Binary::Le),
                _ => None,
            };
            // With everything shown, so is the proof that an inverse takes.
            if kind.is_none_or(plain) && (kind.is_some() || m.operator(op).is_none()) && !(self.full && op == declared::INVERSE) {
                if op == "+" && plain(Binary::Sub) && m.operator("-").is_none() && !self.subtracts(id)
                    && let Some(("-", y)) = self.operation(given[1]) && let [y] = y[..] { return Some(("-", vec![given[0], y])) }
                return Some((op, given))
            }
        }
        let (class, field) = self.m.projection(id)?;
        let f = &m.families[&class];
        if !f.class { return None }
        let given = args.get(f.params.len() + 1..)?.to_vec();
        let field = &f.projections[field];
        let linked = LINKED.into_iter().find(|op| m.operator(op).is_some_and(|(c, name)| c == class && name == field));
        if let Some(op) = linked { return (given.len() == if op == "!" { 1 } else { 2 }).then_some((op, given)) }
        // With everything shown, so is the proof that an inverse takes.
        if self.full && f.operators.iter().any(|o| o.0 == declared::INVERSE && f.projections[o.1] == *field) { return None }
        if let Some((op, operands)) = f.operators.iter().find(|o| f.projections[o.1] == *field).and_then(|o| declared::shown(&o.0)) {
            let designated = matches!(op, "+" | "-" | "*" | "/" | "%" | "<" | "<=") && operands == 2 && m.operator(op).is_some();
            let carrier = self.a.get(*args.first()?);
            if given.len() != operands || designated || carrier == Nat { return None }
            // `x - y` is `x + -y`, unless the type has its own subtraction.
            if op == "+" && matches!(carrier, Var(_)) && plain(Binary::Sub) && m.operator("-").is_none()
                && let Some(("-", y)) = self.operation(given[1]) && let [y] = y[..] { return Some(("-", vec![given[0], y])) }
            return Some((op, given))
        }
        None
    }

    /// What the instances of the operator classes say.
    pub(crate) fn meanings(&mut self) -> Rc<HashMap<u32, Vec<Meaning>>> {
        if let Some(found) = &self.meanings { return found.clone() }
        let m = self.m;
        let mut found: HashMap<u32, Vec<Meaning>> = HashMap::default();
        let symbols = operators::OPERATORS.into_iter().chain([("count", "Position", "position"), ("[]", "Index", "get"), (LITERAL, "FromList", "from_list")]);
        for (symbol, class, method) in symbols {
            let home = if symbol == LITERAL { loops::LIST } else { operators::HOME };
            let Some(class) = m.library(home, &format!("Operator::{class}")) else { continue };
            let family = &m.families[&class];
            let Some(field) = family.projections.iter().position(|p| p == method) else { continue };
            let ids: Vec<_> = m.instances.candidates(std::iter::once(instance::Head::Global(class))
                .chain(family.params.iter().map(|_| instance::Head::Any)).collect()).map(|x| x.0).filter(|&id| m.knows(id)).collect();
            for id in ids {
                let Some((arity, params, operands, term)) = self.method(id, class, field) else { continue };
                // `rem := imod` leaves the operands out.
                let taken = match symbol { "neg" | "count" | "[]" => operands, _ => operands.max(2) };
                let Some(term) = self.with_operands(term, taken - operands) else { continue };
                let operands = taken;
                let (Global(head, _), args) = self.a.head_args(term) else { continue };
                // One that only passes its operands on would be found everywhere.
                if args.is_empty() { continue }
                let symbol = if symbol == "neg" { "-" } else { symbol };
                found.entry(head).or_default().push(Meaning { symbol, arity, params, operands, term });
            }
        }
        // `x + y` of rationals computes to `radd(x, y)`, as the instance of their field says.
        let mut classes: Vec<_> = m.families.iter().filter(|(_, f)| f.class).map(|(&id, f)| (id, f.params.len())).collect();
        classes.sort_unstable();
        for (class, params) in classes {
            let mut ids: Vec<_> = m.instances.candidates(std::iter::once(instance::Head::Global(class))
                .chain((0..params).map(|_| instance::Head::Any)).collect()).map(|x| x.0).filter(|&id| m.knows(id)).collect();
            ids.sort_unstable();
            for id in ids { self.declared_meanings(id, &mut found); }
        }
        let found = Rc::new(found);
        self.meanings = Some(found.clone());
        found
    }

    /// What an instance has for the operators that its class, or one that the
    /// class extends, declares.
    pub(crate) fn declared_meanings(&mut self, id: u32, found: &mut HashMap<u32, Vec<Meaning>>) {
        let m = self.m;
        let Some((arity, params, body)) = self.instance_body(id) else { return };
        let numbers = self.has_every_number(id);
        let mut todo = vec![body];
        while let Some(x) = todo.pop() {
            let (Global(ctor, _), fields) = self.a.head_args(x) else { continue };
            let Some(family) = m.built_by(ctor).and_then(|id| m.families.get(&id)).filter(|f| f.class) else { continue };
            let Some(fields) = fields.get(family.params.len()..) else { continue };
            todo.extend(fields);
            for (op, field) in &family.operators {
                let (Some((symbol, taken)), Some(&(mut term))) = (declared::shown(op), fields.get(*field)) else { continue };
                if matches!(symbol, "0" | "1" | declared::NUMERAL) && !numbers { continue }
                let mut operands = 0;
                while let Lam(_, inner) = self.a.get(term) { term = inner; operands += 1; }
                let Some(term) = self.with_operands(term, taken.saturating_sub(operands)) else { continue };
                let (Global(head, _), args) = self.a.head_args(term) else { continue };
                // The function has these operands last, and no others.
                // `P ↔ Q` has a sign of its own, and is `≈` for statements.
                if self.is(head, "std::core::logic", "Iff") { continue }
                if operands > taken || args.len() < taken || m.projection(head).is_some() || m.arith_op(head).is_some()
                    || !args[args.len() - taken..].iter().zip((0..taken as u32).rev()).all(|(&x, i)| self.a.get(x) == Var(i)) { continue }
                found.entry(head).or_default().push(Meaning { symbol, arity, params, operands: taken, term });
            }
        }
    }

    /// `f(x, y)`, for the `f` of an instance that leaves this many operands out.
    pub(crate) fn with_operands(&mut self, f: E, count: usize) -> Option<E> {
        let mut f = self.a.shift(f, count as u32).ok()?;
        for i in (0..count as u32).rev() { f = self.a.put(Var(i)).and_then(|x| self.a.put(App(f, x))).ok()?; }
        Some(f)
    }

    /// Whether numerals of any size stand for values of the type that this
    /// instance is for. For words they don't, and a multiset has only `0`.
    pub(crate) fn has_every_number(&mut self, id: u32) -> bool {
        let m = self.m;
        let Some(signature) = self.signature(id) else { return false };
        let (Global(class, _), args) = self.a.head_args(signature.result) else { return false };
        let Some(Global(carrier, _)) = args.first().map(|&t| self.a.head_of(t)) else { return false };
        if !m.gives_operators(class).contains(&declared::NUMERAL) { return false }
        let Some(literal) = m.library(operators::HOME, "Operator::Literal") else { return true };
        let Some(limit) = m.families[&literal].projections.iter().position(|p| p == "limit") else { return true };
        let ids: Vec<_> = m.candidates(vec![instance::Head::Global(literal), instance::Head::Global(carrier)]).iter().map(|x| x.0).collect();
        // `None`, or `Some(most)`.
        !ids.into_iter().any(|id| self.method(id, literal, limit).is_some_and(|(_, _, _, limit)| self.a.head_args(limit).1.len() == 2))
    }

    /// Pattern universe parameters `Param(0..arity)` for importing an instance body.
    pub(crate) fn pattern_levels(&mut self, arity: u16) -> Option<u32> {
        let args = (0..arity).map(|k| self.a.levels.put(k::LevelExpr::param(k))).collect::<Result<Vec<_>>>().ok()?;
        self.a.levels.list(args).ok()
    }

    /// The body of an instance, its universe arity, and how many parameters it is under.
    pub(crate) fn instance_body(&mut self, id: u32) -> Option<(u16, usize, E)> {
        let &body = self.m.definitions.get(id as usize)?.as_ref()?;
        let arity = self.m.arity(id);
        let ls = self.pattern_levels(arity)?;
        let mut body = self.a.import(self.m, body, ls, 0).ok()?;
        let mut params = 0;
        while let Lam(_, inner) = self.a.get(body) { body = inner; params += 1; }
        Some((arity, params, body))
    }

    // The body of a method in an instance, under all its parameters.
    pub(crate) fn method(&mut self, id: u32, class: u32, field: usize) -> Option<(u16, usize, usize, E)> {
        let m = self.m;
        let (arity, params, body) = self.instance_body(id)?;
        let (Global(ctor, _), fields) = self.a.head_args(body) else { return None };
        if m.built_by(ctor) != Some(class) { return None }
        let mut body = *fields.get(m.families[&class].params.len() + field)?;
        let mut operands = 0;
        while let Lam(_, inner) = self.a.get(body) { body = inner; operands += 1; }
        Some((arity, params, operands, body))
    }

    /// `at` from the halves that were found: `p` for `p.fst` and `p.snd`, and `(i, j)`
    /// for others if that is one of the `pairs` to write. False if they don't fit.
    pub(crate) fn join_halves(&mut self, found: &mut [Option<E>], pairs: bool) -> bool {
        let halves = std::mem::take(&mut self.halves);
        for &(at, half, types, x) in &halves {
            let other = halves.iter().find(|h| h.0 == at && h.1 != half).map(|h| h.3);
            let whole = |el: &Self, x| match el.a.head_args(x) {
                (Global(id, _), of) if let [_, _, p] = of[..] && let Some((family, half)) = el.m.projection(id)
                    && Some(family) == el.m.library(PAIR, "Pair") => Some((p, half)),
                _ => None,
            };
            let place = match (whole(self, x), other.map(|y| whole(self, y))) {
                (Some((p, own)), None) if own == half => Some(p),
                (Some((p, own)), Some(Some((q, _)))) if own == half && p == q => Some(p),
                _ => None,
            };
            let place = match (place, other, self.m.library(PAIR, "Pair")) {
                (Some(p), ..) => p,
                (None, Some(y), Some(pair)) if pairs && types.iter().all(|&ty| self.a.is_closed(ty)) => {
                    let given = if half == 0 { [types[0], types[1], x, y] } else { [types[0], types[1], y, x] };
                    let ctor = self.m.families[&pair].first_ctor();
                    let Ok(ls) = self.a.levels.list(vec![0; self.m.arity(ctor) as usize]) else { return false };
                    let Ok(p) = self.a.put(Global(ctor, ls)).and_then(|f| self.a.apply(f, &given)) else { return false };
                    p
                }
                _ => return false,
            };
            match found[at] {
                Some(old) if !self.same(old, place) => return false,
                _ => found[at] = Some(place),
            }
        }
        true
    }

    /// The symbol that an instance gives to this call, with its operands.
    pub(crate) fn meant(&mut self, t: E) -> Option<(&'static str, Vec<E>)> {
        let Global(id, _) = self.a.head_of(t) else { return None };
        let meanings = self.meanings();
        for x in meanings.get(&id)? {
            let mut found = vec![None; x.params + x.operands];
            self.halves.clear();
            self.begin_levels(x.arity);
            if !self.matches_part(x.term, t, &mut found) || !self.finish_levels() { continue }
            // Without the proof, nothing says that `xs[i]` could be written here.
            let pairs = x.symbol == "[]" && x.operands == 3 && self.mentions(x.term, 0);
            if !self.join_halves(&mut found, pairs) { continue }
            let mut given = found.split_off(x.params);
            // `xs[i]` can have a proof that is made of the one that the instance gets.
            if x.symbol == "[]" && given.last() == Some(&None) { given.pop(); }
            // Nor does it matter how one knows that a list fits.
            if x.symbol == LITERAL { given.truncate(1); }
            let Some(given) = given.into_iter().collect() else { continue };
            return Some((x.symbol, given))
        }
        None
    }

    /// Whether the type that this function gives has its own subtraction.
    pub(crate) fn subtracts(&mut self, id: u32) -> bool {
        let Some(ty) = self.signature(id).map(|s| self.a.head_of(s.result)) else { return false };
        let meanings = self.meanings();
        meanings.iter().any(|(&f, all)| all.iter().any(|x| x.symbol == "-" && x.operands == 2)
            && self.signature(f).is_some_and(|s| self.a.head_of(s.result) == ty))
    }

    // `i`, for the number that `i` counts as.
    pub(crate) fn position(&mut self, t: E) -> Option<E> {
        match self.meant(t)? { ("count", given) => given.first().copied(), _ => None }
    }

    /// Whether this is an operator at a type that its operands call something
    /// else. With `x: Byte`, `BitVec::to_nat(x + x)` adds in `BitVec(8)`, and
    /// `(x + x).to_nat()` would add in `Byte`.
    pub(crate) fn renamed(&mut self, t: E) -> bool {
        let (Global(id, _), args) = self.a.head_args(t) else { return false };
        if self.m.projection(id).is_none() { return false }
        let Some((_, operands)) = self.operation(t) else { return false };
        let Some(&carrier) = args.first() else { return false };
        operands.into_iter().any(|x| self.type_name(x).is_some_and(|name| !matches!(self.a.head_of(carrier), Global(id, _) if id == name)))
    }

    /// `(out: A, errors: B)`.
    pub(crate) fn named_type(&mut self, names: &[String], mut ty: E) -> Option<String> {
        let mut parts = vec![];
        for _ in 1..names.len() {
            let (Global(_, _), args) = self.a.head_args(ty) else { return None };
            let &[first, rest] = &args[..] else { return None };
            parts.push(first);
            ty = rest;
        }
        parts.push(ty);
        let parts: Vec<_> = names.iter().zip(parts).map(|(name, ty)| format!("{name}: {}", self.term(ty, 0, false))).collect();
        Some(format!("({})", parts.join(", ")))
    }

    /// `x.out`, for a part of a tuple whose type names its parts.
    pub(crate) fn part(&mut self, t: E) -> Option<String> {
        let pair = self.m.library(PAIR, "Pair")?;
        let (mut x, mut path) = (t, vec![]);
        while let (Global(id, _), args) = self.a.head_args(x) && let &[_, _, p] = &args[..]
            && let Some((family, field)) = self.m.projection(id) && family == pair
        {
            x = p;
            path.insert(0, if field == 0 { "fst" } else { "snd" });
            let Some(ty) = self.type_of(x) else { continue };
            let Some((names, _)) = self.a.part_names(self.m, ty).ok()? else { continue };
            let i = (0..names.len()).find(|&i| named::steps(i, names.len()).eq(path.iter().copied()))?;
            if names[i] == "_" { return None }
            let x = self.term(x, ATOM, false);
            return Some(if x == kept::RESULT { names[i].clone() } else { format!("{x}.{}", names[i]) })
        }
        None
    }

    /// The type of a variable, a call or a choice, as far as it is plain.
    pub(crate) fn type_of(&mut self, x: E) -> Option<E> {
        match self.a.head_args(x) {
            (Var(i), args) if args.is_empty() => {
                let ty = *self.types.get(&self.scope.len().checked_sub(i as usize + 1)?)?;
                self.a.shift(ty, i + 1).ok()
            }
            (Global(id, _), args) => {
                let signature = self.signature(id)?;
                if args.len() != signature.domains.len() { return None }
                self.a.instantiate(signature.result, &args).ok()
            }
            // An `if` or a `match` says what it gives.
            (Rec(id, _), args) => {
                let family = self.m.families.get(self.m.recursors.get(&id)?)?;
                if Arena::major(self.m, id)? + 1 != args.len() || family.members != 1 { return None }
                let of = &args[args.len() - family.indices - 1..];
                self.a.apply(args[family.params.len()], of).and_then(|t| self.a.beta(t)).ok()
            }
            _ => None,
        }
    }

    /// The type of a variable or a call, as it was written.
    pub(crate) fn plain_type(&mut self, x: E) -> Option<E> {
        Some(match self.a.head_args(x) {
            (Var(i), args) if args.is_empty() => *self.types.get(&self.scope.len().checked_sub(i as usize + 1)?)?,
            (Global(id, _), args) => {
                let signature = self.signature(id)?;
                if args.len() != signature.domains.len() { return None }
                signature.result
            }
            _ => return None,
        })
    }

    /// The name of a type that a variable or a call has, such as `Byte`.
    pub(crate) fn type_name(&mut self, x: E) -> Option<u32> {
        let ty = self.plain_type(x)?;
        match self.a.head_of(ty) { Global(id, _) if self.m.names_type(id) => Some(id), _ => None }
    }

    /// `i.to_nat()`, where that is a method of the type of `i`.
    pub(crate) fn counted(&mut self, t: E) -> Option<String> {
        let x = self.position(t)?;
        let Global(id, _) = self.a.head_of(t) else { return None };
        if self.full || self.m.projection(id).is_some() || self.is_number(x) || self.renamed(x) { return None }
        let name = self.name(id)?;
        let (owner, method) = name.rsplit_once("::")?;
        let signature = self.signature(id)?;
        let Global(family, _) = self.a.head_of(*signature.domains.last()?) else { return None };
        if self.m.families.get(&family)?.owner != owner { return None }
        let x = self.term(x, ATOM, false);
        Some(format!("{x}.{method}()"))
    }

    /// Whether this is a proof from what is in scope that `xs[i]` doesn't find.
    /// It takes the oldest that says it.
    pub(crate) fn is_later(&mut self, proof: E) -> bool {
        let (head, given) = self.a.head_args(proof);
        // For `A[i, j]` there is one proof for each number.
        if let (Global(id, _), [_, _, row, column]) = (head, &given[..]) && self.is(id, "std::core::logic", "And::mk") {
            return self.is_later(*row) || self.is_later(*column)
        }
        let Var(i) = head else { return false };
        // What a function in scope gives.
        if !given.is_empty() { return true }
        let Some(own) = self.scope.len().checked_sub(i as usize + 1) else { return true };
        if self.scope[own].ends_with('✝') { return true }
        let Some(&ty) = self.types.get(&own) else { return false };
        (0..own).any(|at| !self.scope[at].ends_with('✝')
            && self.types.get(&at).is_some_and(|&x| self.a.shift(x, (own - at) as u32) == Ok(ty)))
    }

    /// Whether `xs[i]` would have another type than this term. An instance is
    /// for the lowest universe, and `xs: List<Byte>` has no `BitVec(8)`.
    pub(crate) fn has_other_items(&mut self, t: E, xs: E) -> bool {
        let (Global(_, ls), given) = self.a.head_args(t) else { return true };
        if self.a.levels.args(ls).to_vec().into_iter().any(|l| self.a.levels.tactic_level(l).is_ok_and(|l| l != k::LevelExpr::zero())) { return true }
        let Some(ty) = self.plain_type(xs) else { return false };
        let of = self.a.head_args(ty).1;
        of.iter().any(|&x| matches!(self.a.head_of(x), Global(id, _) if self.m.names_type(id)
            && !given.iter().any(|&y| matches!(self.a.head_of(y), Global(other, _) if other == id))))
    }

    /// `[a, b]`, for something else that is made from this list. Its type says
    /// what it is, so where nothing tells that, `([a, b]: T)`.
    pub(crate) fn made_from_list(&mut self, t: E, known: bool) -> Option<(u8, String)> {
        let (LITERAL, given) = self.meant(t)? else { return None };
        let mut rest = given[0];
        while let Some([_, tail]) = self.constructed(rest, "List", "Cons").as_deref() { rest = *tail; }
        self.constructed(rest, "List", "Nil")?;
        let ty = if known { None } else { Some(self.type_of(t)?) };
        let text = if rest == given[0] { "[]".into() } else {
            let (Global(id, _), args) = self.a.head_args(given[0]) else { return None };
            self.list(id, &args, true)?.1
        };
        Some((ATOM, match ty { Some(ty) => format!("({text}: {})", self.term(ty, 0, false)), None => text }))
    }

    /// The `i: Index(xs)` or `k: Key(m)` that this is the number/key of, for the same container.
    pub(crate) fn index_of(&mut self, at: E, xs: E) -> Option<E> {
        let (Global(id, _), args) = self.a.head_args(at) else { return None };
        let (family, 0) = self.m.projection(id)? else { return None };
        if self.m.library("std::data::list::index", "Index") == Some(family) {
            // The type of the items, the list, the kind of number and what is known about it.
            return if let [_, own, _, _, i] = args[..] && own == xs { Some(i) } else { None }
        }
        if self.m.library("std::data::map::key", "Key") == Some(family) {
            // The map type, `Keyed` instance, the map, and the key.
            return if let [_, _, own, k] = args[..] && own == xs { Some(k) } else { None }
        }
        None
    }

    /// `xs[i]`, if reading that gives the same term.
    pub(crate) fn element(&mut self, t: E) -> Option<(u8, String)> {
        let ("[]", given) = self.meant(t)? else { return None };
        let [xs, i, ref proof @ ..] = given[..] else { return None };
        if self.full || proof.iter().any(|&p| self.is_later(p)) || self.has_other_items(t, xs) { return None }
        let i = self.position(i).unwrap_or(i);
        let i = self.index_of(i, xs).unwrap_or(i);
        let xs = self.term(xs, ATOM, false);
        // `A[i, j]` is `A[(i, j)]`.
        let i = match self.a.head_args(i) {
            (Global(id, _), given) if let [.., i, j] = given[..] && given.len() == 4
                && self.m.built_by(id).is_some_and(|of| Some(of) == self.m.library(PAIR, "Pair")) =>
                format!("{}, {}", self.term(i, 0, false), self.term(j, 0, false)),
            _ => self.term(i, 0, false),
        };
        Some((ATOM, format!("{xs}[{i}]")))
    }

    /// `x && y` and `x || y`, where `y` needs what `x` says.
    pub(crate) fn joined(&mut self, t: E) -> Option<(u8, String)> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let [x, next] = args[..] else { return None };
        let Lam(claim, y) = self.a.get(next) else { return None };
        if !self.mentions(y, 0) { return None }
        let (op, _) = [("&&", "Condition::also"), ("||", "Condition::unless")].into_iter().find(|x| self.is(id, "std::core::condition", x.1))?;
        if self.m.designated(if op == "&&" { &Binary::And } else { &Binary::Or }).is_some() || self.full { return None }
        let (own, l, r) = powers(op);
        let x = self.condition(x, l);
        self.unnamed(Some(claim));
        let y = self.condition(y, r);
        self.scope.pop();
        Some((own, format!("{x} {op} {y}")))
    }

    /// An order that an instance defines by this one, as `x < y` on words is
    /// by their numbers. Both give the same test.
    pub(crate) fn compared(&mut self, claim: E) -> Option<(&'static str, [E; 2])> {
        let (Global(id, _), args) = self.a.head_args(claim) else { return None };
        let given = *<&[E; 2]>::try_from(&args[..]).ok()?;
        let op = self.m.arith_op(id)?;
        let (op, given) = match self.a.get(given[0]) { Succ(x) if op == "<=" => ("<", [x, given[1]]), _ => (op, given) };
        for x in self.meanings().values().flatten().filter(|x| x.symbol == op && x.operands == 2) {
            let (Global(order, order_ls), args) = self.a.head_args(x.term) else { continue };
            let Some(&Some(body)) = self.m.definitions.get(order as usize) else { continue };
            let Ok(body) = self.a.import(self.m, body, order_ls, 0)
                .and_then(|f| self.a.apply(f, &args)).and_then(|x| self.a.beta(x)) else { continue };
            let (Global(id, _), sides) = self.a.head_args(body) else { continue };
            if self.m.arith_op(id) != Some(op) || sides.len() != 2 { continue }
            let mut found = vec![None; x.params + 2];
            self.begin_levels(x.arity);
            if !(self.matches(sides[0], given[0], &mut found) && self.matches(sides[1], given[1], &mut found) && self.finish_levels()) { continue }
            if let [Some(p), Some(q)] = found[x.params..] { return Some((op, [p, q])) }
        }
        None
    }

    /// Whether this is only a number, so that its text doesn't tell its type.
    pub(crate) fn is_number(&mut self, x: E) -> bool {
        matches!(self.a.get(x), Lit(_) | Big(_)) || self.word(x).is_some() || match self.operation(x) {
            Some((declared::NUMERAL, args)) => !matches!(self.a.get(args[0]), Lit(0 | 1)),
            Some(("+" | "-" | "*" | "/" | "%", args)) => args.iter().all(|&x| self.is_number(x)),
            Some((_, args)) => args.is_empty(),
            None => self.raised(x).is_some() || self.base(x).is_some_and(|x| self.is_number(x)),
        }
    }

    /// The `x` of `x ^ n`.
    pub(crate) fn base(&mut self, t: E) -> Option<E> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        (self.m.symbol_of(id) == Some("^") && args.len() == self.signature(id)?.domains.len()).then(|| args[args.len() - 2])
    }

    /// The type of a number that is written without it.
    pub(crate) fn float_type(&mut self, x: E) -> Option<String> {
        if let Some(x) = self.base(x) { return self.float_type(x) }
        let Some(ty) = self.type_of(x) else {
            // The operands have the same type.
            return self.operation(x)?.1.into_iter().find_map(|x| self.float_type(x))
        };
        Some(self.term(ty, 0, false))
    }

    /// Whether two sides are numbers, and one has a `↑`, so that nothing says what type they have.
    pub(crate) fn both_float(&mut self, x: E, y: E) -> bool {
        !self.full && self.is_number(x) && self.is_number(y) && (self.floats(x) || self.floats(y))
    }

    pub(crate) fn floats(&mut self, x: E) -> bool {
        self.raised(x).is_some() || self.base(x).is_some_and(|x| self.floats(x)) || self.operation(x).is_some_and(|(_, args)| args.iter().any(|&x| self.floats(x)))
    }

    /// The `x` of `↑x`, from one step or from the shortest way of several.
    pub(crate) fn raised(&mut self, t: E) -> Option<E> {
        if self.full { return None }
        // A number is written without it.
        let number = |el: &Self, x| el.a.words(el.a.get(x)).is_some();
        if let Some((declared::NUMERAL, args)) = self.operation(t) { return args.first().copied().filter(|&x| !number(self, x)) }
        let (mut found, mut at, mut way) = (None, t, vec![]);
        while let (Global(id, _), args) = self.a.head_args(at)
            && (self.m.symbol_of(id) == Some(cast::UP) || self.m.whole_number() == Some(id)) {
            let modes = self.m.modes.get(&id).map_or(&[][..], Vec::as_slice);
            let slot = (0..args.len()).find(|&i| !modes.get(i).is_some_and(|p| matches!(p.mode, Mode::Implicit | Mode::Inst)))?;
            if slot + 1 != args.len() || number(self, args[slot]) { break }
            way.insert(0, id);
            let (from, to) = self.m.step_of(id).ok()?;
            // A function to every type of a class is for those that no other goes to.
            if to == cast::Kind::Any && !args.first().is_some_and(|&t| matches!(self.a.head_of(t), Var(_))) { break }
            let (_, to) = self.m.step_of(*way.last()?).ok()?;
            // One step is always the way. Of several, only the shortest, and a
            // `Nat` could have a way of its own.
            if way.len() > 1 && (from == cast::Kind::Nat || self.m.ways(from, to) != [way.clone()]) { break }
            at = args[slot];
            found = Some(at);
        }
        found
    }

    // The number of a word that could be written as one.
    pub(crate) fn word(&mut self, t: E) -> Option<String> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let [width, code] = args[..] else { return None };
        if self.full || !self.is(id, "std::data::bitvec::core", "BitVec::of_nat") { return None }
        let n = self.a.words(self.a.get(code))?.to_vec();
        let fits = n.is_empty() || matches!(self.a.get(width), Lit(w) if (n.len() as u64 * 64 - u64::from(n.last()?.leading_zeros())) <= w);
        (fits && self.m.library(operators::HOME, "Operator::Literal").is_some()).then(|| k1_arena::nat::decimal(&n))
    }

    pub(crate) fn infix(&mut self, op: &str, args: &[E], known: bool) -> (u8, String) {
        match *args {
            // The proof that it has an inverse goes without saying.
            [x, _] if op == declared::INVERSE => (ATOM, format!("{}⁻¹", self.term(x, ATOM, false))),
            [x, y] if op == "*" && let Some((declared::INVERSE, over)) = self.operation(y) => {
                let (own, l, r) = powers("/");
                let (x, y) = (self.term(x, l, false), self.term(over[0], r, false));
                (own, format!("{x} / {y}"))
            }
            [x] => (PREFIX, format!("{op}{}", self.term(x, PREFIX, false))),
            [x, y] => {
                let (own, l, r) = powers(op);
                // A count has a type of its own.
                let count = matches!(op, "<<" | ">>");
                let number = !count && self.is_number(x);
                let y = if count { self.position(y).unwrap_or(y) } else { y };
                if !count && self.both_float(x, y) {
                    // Where a module links an operator to a class, only an operand tells the type.
                    if !matches!(op, "<" | "<=" | "≈" | "#" | "∣") && self.m.operator(op).is_none() { return (own, format!("{} {op} {}", self.term(x, l, known), self.term(y, r, true))) }
                    if let Some(ty) = self.float_type(x) {
                        return (own, format!("({}: {ty}) {op} {}", self.term(x, 0, true), self.term(y, r, true)))
                    }
                }
                let (x, y) = (self.term(x, l, number), self.term(y, r, !number));
                (own, format!("{x} {op} {y}"))
            }
            _ => (ATOM, self.write(op)),
        }
    }

    // Records

    pub(crate) fn record(&mut self, t: E, id: u32, args: &[E]) -> Option<(u8, String)> {
        let m = self.m;
        if let Some((family, field)) = self.m.projection(id) {
            let f = &m.families[&family];
            let at = f.params.len() + f.indices;
            let base = *args.get(at)?;
            if !self.full && args.len() >= 3 && self.m.library(PAIR, "Pair") == Some(family) {
                let head = (0..args.len() - 3).try_fold(t, |t, _| match self.a.get(t) { App(f, _) => Some(f), _ => None })?;
                if let Some(text) = self.part(head) {
                    let rest: Vec<_> = args[3..].iter().map(|&x| (x, true)).collect();
                    return Some((ATOM, self.applied(text, &rest)))
                }
            }
            // An instance without a name is found again from the arguments.
            let unnamed = if let Global(instance, _) = self.a.head_of(base) { self.name(instance).is_some_and(|n| n.starts_with('$')) } else { false };
            let base = if unnamed { self.term(*args.first().filter(|_| f.class)?, ATOM, false) } else { self.receiver(base, &f.projections[field]) };
            let text = format!("{base}.{}", f.projections[field]);
            let hidden = f.hidden.iter().find(|h| h.0 == field).map_or(&[][..], |h| &h.1);
            let rest: Vec<_> = args[at + 1..].iter().enumerate().filter(|(i, _)| !hidden.get(*i).is_some_and(|&h| h)).map(|(_, &x)| (x, true)).collect();
            return Some((ATOM, self.applied(text, &rest)));
        }
        let family = m.built_by(id)?;
        let f = &m.families[&family];
        let (params, fields) = args.split_at_checked(f.params.len())?;
        if !f.eta || fields.len() != f.projections.len() { return None }
        // Another first part leaves nothing of a pair to go on from.
        if self.m.library(PAIR, "Pair") == Some(family) { return None }
        let (base, changes) = self.changes(family, params, fields)?;
        let base = self.term(base, UPDATE, false);
        let changes: Vec<_> = changes.into_iter().map(|(name, x)| format!("{name} = {}", self.term(x, 0, true))).collect();
        Some((UPDATE, format!("{base} with {{ {} }}", changes.join(", "))))
    }

    // A field of a parent is written as if it were the record's own.
    pub(crate) fn receiver(&mut self, mut x: E, field: &str) -> String {
        while let (Global(id, _), args) = self.a.head_args(x)
            && let Some((family, at)) = self.m.projection(id)
            && let f = &self.m.families[&family]
            && at < f.parents.len() && !f.projections.iter().any(|p| p == field)
            && args.len() == f.params.len() + 1
        { x = args[f.params.len()]; }
        // An unnamed bound is reached through its type.
        if let Var(i) = self.a.get(x) && let Some(name) = self.scope.len().checked_sub(i as usize + 1).map(|at| &self.scope[at])
            && let Some(of) = name.strip_prefix(BOUND) {
            let text = if of.starts_with(OPAQUE) { format!("({of})") } else { of.to_owned() };
            return self.write(text);
        }
        self.term(x, ATOM, false)
    }

    /// The record that a constructor call changes, and the fields it sets.
    pub(crate) fn changes(&mut self, family: u32, params: &[E], fields: &[E]) -> Option<(E, Vec<(String, E)>)> {
        let m = self.m;
        let f = &m.families[&family];
        let mut base = None;
        for (i, &x) in fields.iter().enumerate() {
            let found = self.kept(family, params, i, x).or_else(|| {
                // A parent changed in place shows the record it belongs to.
                let (parent, args) = self.parent_fields(f, i, x)?;
                let (outer, inner) = args.split_at(m.families[&parent].params.len());
                let (old, _) = self.changes(parent, outer, inner)?;
                self.kept(family, params, i, old)
            });
            if let Some(x) = found { base = Some(x); break }
        }
        let base = base?;
        let mut changes = vec![];
        for (i, &x) in fields.iter().enumerate() {
            if let Some(old) = self.kept(family, params, i, x) && self.same(old, base) { continue }
            if let Some((parent, args)) = self.parent_fields(f, i, x)
                && let (outer, inner) = args.split_at(m.families[&parent].params.len())
                && let Some((old, more)) = self.changes(parent, outer, inner)
                && let Some(old) = self.kept(family, params, i, old) && self.same(old, base)
            {
                changes.extend(more);
                continue
            }
            changes.push((f.projections[i].clone(), x));
        }
        (!changes.is_empty()).then_some((base, changes))
    }

    /// The parent built at field `i`, and what its constructor is given.
    pub(crate) fn parent_fields(&self, f: &Family, i: usize, x: E) -> Option<(u32, Vec<E>)> {
        let &parent = f.parents.get(i)?;
        let (Global(ctor, _), args) = self.a.head_args(x) else { return None };
        let p = self.m.families.get(&parent)?;
        (self.m.built_by(ctor) == Some(parent) && args.len() == p.params.len() + p.projections.len())
            .then_some((parent, args))
    }

    // `s`, if this is field `i` of `s`.
    // An update can't change the type, so `s` has these parameters.
    pub(crate) fn kept(&mut self, family: u32, params: &[E], i: usize, x: E) -> Option<E> {
        let (Global(id, _), args) = self.a.head_args(x) else { return None };
        let (&s, own) = args.split_last()?;
        (self.m.projection(id)? == (family, i) && own.len() == params.len() && own.iter().zip(params).all(|(&x, &y)| self.same(x, y))).then_some(s)
    }

    // Text and lists

    pub(crate) fn constructed(&self, t: E, owner: &str, name: &str) -> Option<Vec<E>> {
        let (Global(id, _), args) = self.a.head_args(t) else { return None };
        let f = &self.m.families[&self.m.built_by(id)?];
        (f.owner == owner && f.named_constructor(name) == Some(id)).then(|| args[f.params.len().min(args.len())..].to_vec())
    }

    pub(crate) fn literal(&mut self, t: E) -> Option<String> {
        if let Some(c) = self.character(t) { let text = escaped(&[c], '\'', false, usize::MAX); return Some(self.write(text)) }
        if let Some(c) = self.byte(t) && (32..127).contains(&c) {
            let text = format!("b{}", escaped(&[c], '\'', true, usize::MAX));
            return Some(self.write(text));
        }
        let (items, bytes) = match self.constructed(t, "String", "mk") {
            Some(args) => (*args.first()?, false),
            None => (t, true),
        };
        let mut codes = vec![];
        let mut rest = items;
        while let Some([x, tail]) = self.constructed(rest, "List", "Cons").as_deref() {
            codes.push(if bytes { self.byte(*x)? } else { self.character(*x)? });
            rest = *tail;
        }
        self.constructed(rest, "List", "Nil")?;
        // An empty list has no bytes to tell what it is.
        if bytes && codes.iter().filter(|c| (32..127).contains(*c)).count() * 2 <= codes.len() { return None }
        let text = escaped(&codes, '"', bytes, if self.max < 16 { 24 } else { usize::MAX });
        Some(self.write(if bytes { format!("b{text}") } else { text }))
    }

    /// The bytes of a list that is written out.
    pub(crate) fn bytes(&mut self, t: E) -> Option<Vec<u32>> {
        let (mut codes, mut rest) = (vec![], t);
        while let Some([x, tail]) = self.constructed(rest, "List", "Cons").as_deref() {
            codes.push(self.byte(*x)?);
            rest = *tail;
        }
        self.constructed(rest, "List", "Nil").map(|_| codes)
    }

}
