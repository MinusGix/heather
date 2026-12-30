//! `by rule(@T)` makes rules for the optimizer out of a theorem `T` that ends in
//! `l == r`. Both sides are read into code as `read` does it, and so are the
//! conditions, as bits. `stated` in `lib/native/optimize/rules.hthr` turns the
//! code into expressions with a proof, or says why there are none. A
//! `rule theorem` asks twice: for the expressions, and for the proof.
//! `by rules` is a list of every rule in scope.
//! docs/native/compiler-design.md, section 9, says more.
use super::*;

const PLACES: terms::Listed = &[
    ("native::native", &["Program::empty"]),
    ("native::read", &["small_start"]),
    ("native::optimize::pieces", &["Equation", "Sides", "Checked", "AllRight", "checked_right", "tests", "AllTrue", "Rules", "rules_with"]),
    ("native::optimize::rules", &["Refusal", "stated", "Stated::mk", "not_true", "same_false", "named", "all_rules"]),
];

impl crate::Module {
    /// The names that `rule` looks up besides those of `read`.
    pub fn rule_names() -> impl Iterator<Item = String> { terms::names(PLACES).chain(["Bool::not", "Bool::same"].map(str::to_owned)) }
}

/// What a parameter of the theorem is to the rule.
enum Part {
    Variable,
    /// A proof of it: it is about the widths alone, or `Constant(c)`.
    Given(Local),
    /// Its bit, that this is true, and a proof of the condition from that. The
    /// last one has the proof about the bit as one more entry of the context.
    Condition { bit: Local, says: Local, yes: Local },
}

/// The theorem for some widths: its parameters, each over the ones before, and
/// its two sides over all of them.
/// `known` says which variables have to be constants.
struct Claim { theorem: Local, params: Vec<(Local, Part)>, known: Vec<bool>, ty: Local, sides: [Local; 2] }

/// How many entries of the context come before the variables.
const BEFORE: usize = 2;

impl Elab<'_, '_> {
    /// Whether `ty` is `Native::Optimize::Rules` (i.e. `List<Equation>`).
    fn is_rules_list(&mut self, ty: Local, d: usize) -> Result<bool> {
        let ty = self.a.zonk(ty)?;
        let rules = self.module.known("native::optimize::pieces::Native::Optimize::Rules");
        if matches!(self.a.get(ty), N::Global(id, _) if Some(id) == rules) { return Ok(true) }
        let ty = self.a.whnf(self.module, ty, d)?;
        if matches!(self.a.get(ty), N::Global(id, _) if Some(id) == rules) { return Ok(true) }
        let (list, eq) = (self.module.known("List"), self.module.known("native::optimize::pieces::Native::Optimize::Equation"));
        if let (N::Global(id, _), args) = self.a.head_args(ty) && Some(id) == list && let [elem] = args.as_slice() {
            let elem = self.a.whnf(self.module, *elem, d)?;
            return Ok(matches!(self.a.get(elem), N::Global(id, _) if Some(id) == eq))
        }
        Ok(false)
    }

    pub(crate) fn optimizer_rules(&mut self, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        let (arg, rest) = match args {
            [arg] => (arg, None),
            [arg, sides, right] => (arg, Some((sides, right))),
            _ => return Err(err("`rule` takes the name of a theorem")),
        };
        self.resolve()?;
        self.a.fuel = crate::CERTIFICATE_GAS;
        // Clear `naming` while resolving `@T` so `register rule rules;` or `rule theorem sides`
        // resolves to the existing declaration rather than the generated `…::rules` / `…::sides`.
        let naming = self.naming.take();
        let inferred = self.infer(arg.kind.value, d);
        self.naming = naming;
        let (theorem, ty) = inferred?;
        let N::Global(id, _) = self.a.get(theorem) else { return Err(err("`rule` takes the name of a theorem")) };
        let ty = self.a.zonk(ty)?;
        if self.is_rules_list(ty, d)? {
            if rest.is_some() { return Ok(theorem) }
            let all_right = self.module.known("native::optimize::pieces::Native::Optimize::AllRight");
            if let (N::Global(gid, _), _) = self.a.head_args(goal) && Some(gid) == all_right {
                return self.a.put(N::Triv(0))
            }
            let list = self.module.known("List").ok_or_else(|| err("`rule` needs `List`"))?;
            let nil = self.module.families.get(&list).and_then(|f| f.named_constructor("Nil")).ok_or_else(|| err("`rule` needs `List::Nil`"))?;
            let sides = self.module.known(s::rules::SIDES).ok_or_else(|| err("`register rule` needs `import native::optimize::rules;`"))?;
            let (nil, _) = self.global(nil, Some(vec![0; self.module.arity(nil).into()]))?;
            let (sides, _) = self.global(sides, Some(vec![0; self.module.arity(sides).into()]))?;
            return self.a.apply(nil, &[sides])
        }
        if let Some((sides_arg, right_arg)) = rest {
            let (sides, _) = self.infer(sides_arg.kind.value, d)?;
            let (right, _) = self.infer(right_arg.kind.value, d)?;
            let with = self.module.known("native::optimize::pieces::Native::Optimize::rules_with").ok_or_else(|| err("`register rule` needs `import native::optimize::rules;`"))?;
            let (with, _) = self.global(with, Some(vec![0; self.module.arity(with).into()]))?;
            return self.a.apply(with, &[sides, right])
        }
        // The theorem is in this file, unless someone wrote the call by hand.
        let span = self.ast[arg.kind.value].span;
        let written = self.ast.decls.iter().find_map(|n| match &n.kind.item { s::Item::Theorem(h, ..) if h.name.span == span => Some(h), _ => None });
        let names: Vec<_> = match written {
            Some(h) => h.params.iter().map(|p| self.ast[p.kind.name.kind].to_owned()).collect(),
            None => self.module.modes.get(&id).into_iter().flatten().map(|p| p.label().unwrap_or("_").to_owned()).collect(),
        };
        let mut rules = vec![];
        self.rules_of(theorem, ty, &names, &mut rules, d)?;
        if rules.is_empty() { return Err(err("no widths fulfill the conditions of this rule")) }
        let mut t = Terms::new(self, d)?;
        t.also(PLACES);
        let right = t.id("AllRight");
        if let (N::Global(id, _), _) = t.el.a.head_args(goal) && id == right {
            let checked = t.global("Checked")?;
            let rules = t.list_of(checked, &rules)?;
            return t.call("checked_right", &[rules])
        }
        let sides = rules.iter().map(|&x| t.el.a.head_args(x).1[0]).collect::<Vec<_>>();
        let of = t.global("Sides")?;
        t.list_of(of, &sides)
    }

    /// The rules of every `rule theorem` in scope, in the order of declaration,
    /// each with the name of what declares it.
    pub(crate) fn every_rule(&mut self, args: &[Node<Arg>], d: usize) -> Result<Local> {
        ensure(args.is_empty(), "`rules` takes no arguments")?;
        self.resolve()?;
        self.module.reads.borrow_mut().record_table("rule");
        let mut ids = self.module.registrations.optimizer.clone();
        ids.sort_unstable();
        let mut t = Terms::new(self, d)?;
        t.also(PLACES);
        let equation = t.global("Equation")?;
        let lists = ids.into_iter().map(|id| {
            let name = t.el.module.global_name(id);
            let codes: Vec<_> = name.strip_suffix("::rules").unwrap_or(&name).bytes().map(u32::from).collect();
            let (byte, codes) = t.el.bytes(&codes)?;
            let (name, rules) = (t.list_of(byte, &codes)?, t.global_id(id)?);
            t.call("named", &[name, rules])
        }).collect::<Result<Vec<_>>>()?;
        let ty = t.list_type(equation)?;
        let lists = t.list_of(ty, &lists)?;
        t.call("all_rules", &[lists])
    }

    /// One rule for each choice of the widths. Those are the numbers and the
    /// `Width`s that the theorem starts with.
    fn rules_of(&mut self, theorem: Local, ty: Local, names: &[String], out: &mut Vec<Local>, d: usize) -> Result<()> {
        let ty = self.a.whnf(self.module, ty, d)?;
        if let N::Pi(a, b) = self.a.get(ty) && let of = self.a.whnf(self.module, a, d)?
            && let named = self.module.known("native::value::Native::Width").is_some_and(|w| matches!(self.a.get(of), N::Global(id, _) if id == w))
            && (named || of == Local::NAT) {
            for w in Width::ALL {
                let w = if named { let mut t = Terms::new(self, d)?; t.width(w)? } else { self.a.put(N::Lit(w.bits()))? };
                let (theorem, ty) = (self.a.put(N::App(theorem, w))?, self.a.sub(b, w)?);
                self.rules_of(theorem, ty, names, out, d)?;
            }
            return Ok(())
        }
        let level = self.ctx.len();
        let claim = self.claim_of(theorem, ty, names, d);
        self.ctx.truncate(level);
        // It isn't about these widths.
        let Some(claim) = claim? else { return Ok(()) };
        // The name of variable `k`, for a message.
        let widths = names.len().saturating_sub(claim.params.len());
        let variables: Vec<_> = claim.params.iter().enumerate().filter(|(_, p)| matches!(p.1, Part::Variable)).map(|(i, _)| names.get(widths + i).map_or("_", |n| n)).collect();
        let mut reader = Reader::new(self, d, false)?;
        if let Some(name) = reader.t.also(PLACES) { return Err(err(format!("`rule` needs `import native::optimize::rules;` (there is no `{name}`)"))) }
        let rule = reader.stated(&claim, &variables)?;
        out.push(rule);
        Ok(())
    }

    fn claim_of(&mut self, theorem: Local, mut ty: Local, names: &[String], d: usize) -> Result<Option<Claim>> {
        // The widths are gone, so the names count from the end.
        let mut left = 0;
        let mut t = ty;
        while let N::Pi(_, b) = self.a.get(t) { (left, t) = (left + 1, b); }
        let widths = names.len().saturating_sub(left);
        let (mut params, mut stated): (Vec<(Local, Part)>, _) = (vec![], ty);
        let mut known = vec![];
        let marked = self.module.known("native::optimize::rules::Native::Constant");
        while let N::Pi(a, b) = self.a.get(ty) {
            let name = names.get(widths + params.len()).and_then(|n| self.ast.symbols.iter().position(|s| s == n));
            let of = self.a.whnf(self.module, a, d)?;
            let part = match self.a.head_of(of) {
                N::Global(id, _) if ["BitVec", "Bool"].iter().any(|n| self.module.known(n) == Some(id)) => { known.push(false); Part::Variable }
                N::Nat => return Err(err("a variable of a rule is a word or a bit. A width comes before all of those, and another number is `to_nat` of a word")),
                N::Global(id, _) if self.module.known("List") == Some(id) =>
                    return Err(err("a variable of a rule is a word or a bit. Operations on buffers stay in the order in which they are written")),
                _ if let (N::Global(id, _), args) = self.a.head_args(a) && Some(id) == marked => {
                    let N::Var(i) = self.a.get(args[1]) else { return Err(err("`Constant` takes a variable of the rule")) };
                    let at = params.len() - 1 - i as usize;
                    known[params[..at].iter().filter(|p| matches!(p.1, Part::Variable)).count()] = true;
                    Part::Given(self.a.put(N::Triv(0))?)
                }
                _ => match self.condition_of(a, &params, d)? {
                    Some(part) => part,
                    None => return Ok(None),
                },
            };
            params.push((a, part));
            self.ctx.push((name.map(|i| s::SymId(i as u32)), a));
            (stated, ty) = (b, self.a.whnf(self.module, b, d)?);
        }
        let N::Id(of, l, r) = self.a.get(ty) else {
            let shown = self.format_local(stated, self.ctx.len());
            return Err(err(format!("a rule is a theorem that ends in `l == r`, and this one ends in `{shown}`")))
        };
        Ok(Some(Claim { theorem, params, known, ty: of, sides: [l, r] }))
    }

    /// `None` if it is about the widths alone and false.
    fn condition_of(&mut self, claim: Local, before: &[(Local, Part)], d: usize) -> Result<Option<Part>> {
        let level = self.carrier_level(claim, d)?;
        let sort = self.a.put(N::Sort(level))?;
        let c = self.tested(claim, sort, d)?;
        let (bit, bool) = c.answer();
        for (i, (_, part)) in before.iter().rev().enumerate() {
            if matches!(part, Part::Condition { .. }) && self.a.depends_on(bit, i as u32, d)? {
                return Err(err("a condition of a rule can't be about the proof of another one"))
            }
        }
        let given = self.claim(&c)?;
        let yes = self.yes(&c, given)?;
        if self.a.is_closed(bit) {
            let (value, no) = (self.a.whnf(self.module, bit, d)?, self.truth(bool, false)?);
            if value == no { return Ok(None) }
            let refl = self.a.put(N::Refl(bool, bit))?;
            return Ok(Some(Part::Given(self.a.sub(yes, refl)?)))
        }
        let says = self.says(&c, true)?;
        Ok(Some(Part::Condition { bit: self.a.zonk(bit)?, says: self.a.zonk(says)?, yes: self.a.zonk(yes)? }))
    }
}

impl Reader<'_, '_, '_> {
    /// Code for `x`, which goes out by one label.
    fn one_way(&mut self, x: Local, ty: Local, scope: &Scope) -> Result<Read> {
        let (us, put) = self.put_all(ty)?;
        let dest = self.dest(vec![us], To::Label(0), ty, put)?;
        self.tail(self.t.exp(x), ty, scope.clone(), &dest)
    }

    fn stated(&mut self, claim: &Claim, names: &[&str]) -> Result<Local> {
        // The context: a program, nothing that it needs, the variables, and
        // later that each condition is true.
        let (program, unit, triv) = (self.t.global("Program")?, self.t.put(N::Unit(0))?, self.t.put(N::Triv(0))?);
        self.t.ctx.extend([program, unit]);
        let count = names.len();
        self.t.parameters = (BEFORE, count);
        let mut us = vec![];
        for (ty, _) in claim.params.iter().filter(|p| matches!(p.1, Part::Variable)) {
            let ty = self.t.copy(*ty)?;
            let Some(u) = self.machine(ty)? else { return self.refuse(ty, "no register holds a word of this width") };
            us.push(u);
            self.t.ctx.push(ty);
        }
        let mut scope = self.t.empty_scope()?;
        for (i, &u) in us.iter().enumerate() {
            let x = self.t.var(count - 1 - i)?;
            let at = scope.size;
            scope = self.grow(&scope, u, x)?;
            let ty = self.t.shift(self.t.ctx[BEFORE + i], count - i)?;
            self.hold(x, ty, &[(at, u)])?;
        }
        // The conditions, and then the sides where these are true.
        let (mut env, mut bits, mut k) = (Src { x: triv, env: None, level: 0, of: None }, vec![], 0);
        for (_, part) in &claim.params {
            let x = match part {
                Part::Variable => { k += 1; self.t.var(count - k)? }
                Part::Condition { bit, .. } => { bits.push(self.t.term(&self.t.child(&env, *bit))?); triv }
                Part::Given(proof) => self.t.term(&self.t.child(&env, *proof))?,
            };
            env = self.t.bind(&env, triv, x);
        }
        let tests = vec![Ty::Bit; bits.len()];
        let (all, ty) = (self.t.tuple(&tests, &bits)?, self.t.vals(&tests)?);
        let when = self.one_way(all, ty, &scope)?;
        let (mut env, mut says, mut given, mut k) = (Src { x: triv, env: None, level: 0, of: None }, vec![], vec![], 0);
        for (_, part) in &claim.params {
            let x = match part {
                Part::Variable => { k += 1; self.entry_at(BEFORE + k - 1)? }
                Part::Condition { bit, says: s, yes } => {
                    let (s, bit) = (self.t.term(&self.t.child(&env, *s))?, self.t.term(&self.t.child(&env, *bit))?);
                    says.push(self.t.name(s)?);
                    self.t.ctx.push(s);
                    let w = self.t.var(0)?;
                    let (mut bit, mut proof) = (self.t.shift(bit, 1)?, w);
                    let fact = (self.t.name(bit)?, true, self.t.name(proof)?);
                    self.facts.push(fact);
                    // `!b`, and `b == false` as a test.
                    let (no, not, same) = (self.bit(false)?, self.t.known("Bool::not")?, self.t.known("Bool::same")?);
                    let of = match self.t.el.a.head_args(bit) {
                        (N::Global(id, _), args) if id == not => Some(("not_true", args[0])),
                        (N::Global(id, _), args) if id == same && args[1] == no => Some(("same_false", args[0])),
                        _ => None,
                    };
                    if let Some((lemma, b)) = of {
                        (bit, proof) = (b, self.t.call(lemma, &[b, proof])?);
                        let fact = (self.t.name(bit)?, false, self.t.name(proof)?);
                        self.facts.push(fact);
                    }
                    let with = self.t.bind(&env, *yes, w);
                    self.t.term(&with)?
                }
                Part::Given(proof) => self.t.term(&self.t.child(&env, *proof))?,
            };
            given.push((x, self.t.level()));
            env = self.t.bind(&env, triv, x);
        }
        let sides = claim.sides.map(|x| self.t.term(&self.t.child(&env, x)));
        let ty = self.t.term(&self.t.child(&env, claim.ty))?;
        let Some(t) = self.machine(ty)? else { return self.refuse(ty, "a rule gives a word or a bit") };
        let [l, r] = sides;
        let (left, right) = (self.one_way(l?, ty, &scope)?, self.one_way(r?, ty, &scope)?);
        if let Some(&entry) = self.called.first() {
            let id = match entry { native::CalledEntry::Native(id) | native::CalledEntry::NativeOn(id) | native::CalledEntry::ExternC(id) => id };
            let name = self.t.el.module.display_name(id).unwrap_or_default();
            return Err(err(format!("a rule can't call `{name}`. It replaces one operation, and what a call does isn't known there")))
        }
        let given = given.into_iter().map(|(x, level)| self.t.shift(x, self.t.level() - level)).collect::<Result<Vec<_>>>()?;
        let theorem = self.t.copy(claim.theorem)?;
        let same = self.t.apply(theorem, &given)?;
        let same = self.t.name(same)?;

        // The same for the values of the variables as one tuple, in the empty program.
        self.t.ctx.clear();
        let (vars, t, n) = (self.t.tys(&us)?, self.t.ty(t)?, self.t.number(tests.len())?);
        let empty = self.t.global("Program::empty")?;
        let does = self.t.call("Returns", &[empty])?;
        let values = self.t.vals(&us)?;
        self.t.ctx.push(values);
        let v = self.t.var(0)?;
        let mut args = vec![empty, triv];
        let mut rest = v;
        for i in 0..count {
            let (a, b) = (self.t.val(us[i])?, self.t.vals(&us[i + 1..])?);
            args.push(self.t.call("Pair::fst", &[a, b, rest])?);
            rest = self.t.call("Pair::snd", &[a, b, rest])?;
        }
        let mut small = (triv, unit);
        for _ in 0..count { small = (self.t.call("Pair::mk", &[unit, small.1, triv, small.0])?, self.t.call("Pair", &[unit, small.1])?); }
        let small = self.t.call("small_start", &[vars, v, small.0])?;
        let value = self.at_entries(when.value, &args)?;
        let asked = self.at_entries(when.proof, &args)?;
        let asked = self.t.apply(asked, &[small])?;
        let all = self.t.call("AllTrue", &[n, value])?;
        let types = says.into_iter().map(|s| self.at_entries(s, &args)).collect::<Result<Vec<_>>>()?;
        let (bits, asked) = (self.t.lam(values, value)?, self.t.lam(values, asked)?);
        self.t.ctx.push(all);
        for x in &mut args { *x = self.t.shift(*x, 1)?; }
        let small = self.t.shift(small, 1)?;
        let types = types.into_iter().map(|x| self.t.shift(x, 1)).collect::<Result<Vec<_>>>()?;
        let mut tails = vec![unit];
        for &s in types.iter().rev() { tails.push(self.t.call("Pair", &[s, tails[tails.len() - 1]])?); }
        let mut rest = self.t.var(0)?;
        for (i, &s) in types.iter().enumerate() {
            let tail = tails[types.len() - 1 - i];
            args.push(self.t.call("Pair::fst", &[s, tail, rest])?);
            rest = self.t.call("Pair::snd", &[s, tail, rest])?;
        }
        let mut fields = vec![vars, t, n, left.code, right.code, when.code, does, bits, asked];
        let mut over = |me: &mut Self, f: Fun, more: Option<Local>| -> Result<()> {
            let mut x = me.at_entries(f, &args)?;
            if let Some(more) = more { x = me.t.apply(x, &[more])?; }
            x = me.t.lam(all, x)?;
            fields.push(me.t.lam(values, x)?);
            Ok(())
        };
        over(self, left.value, None)?;
        over(self, right.value, None)?;
        over(self, same, None)?;
        over(self, left.proof, Some(small))?;
        over(self, right.proof, Some(small))?;
        self.t.ctx.clear();
        let stated = self.t.call("Stated::mk", &fields)?;
        fields.truncate(6);
        fields.push(stated);
        let (bool, known) = (self.t.global_id(self.boolean)?, claim.known.iter().map(|&k| self.bit(k)).collect::<Result<Vec<_>>>()?);
        fields.insert(0, self.t.list_of(bool, &known)?);
        let found = self.t.call("stated", &fields)?;
        self.equation_or(found, names)
    }

    /// Entry `i` of the context.
    fn entry_at(&mut self, i: usize) -> Result<Local> { self.t.var(self.t.level() - 1 - i) }

    /// A function of the first entries of a context, for these entries.
    fn at_entries(&mut self, f: Fun, args: &[Local]) -> Result<Local> { self.t.apply(f.f, &args[..f.level]) }

    /// The rule, with its expressions written out, or why there is none.
    fn equation_or(&mut self, found: Local, names: &[&str]) -> Result<Local> {
        let odd = || err("`rule`: the two sides didn't come out as expressions");
        let found = self.t.whnf(found)?;
        let (N::Global(id, _), args) = self.t.el.a.head_args(found) else { return Err(odd()) };
        let or = self.t.known("Or")?;
        let refused = self.t.el.module.families[&or].named_constructor("Inl") == Some(id);
        let &[_, _, found] = &args[..] else { return Err(odd()) };
        let found = self.t.whnf(found)?;
        let (N::Global(id, _), args) = self.t.el.a.head_args(found) else { return Err(odd()) };
        if !refused {
            let (&right, data) = args.split_last().unwrap();
            let mut out = self.t.global_id(id)?;
            for &x in data { let x = self.data(x)?; out = self.t.apply(out, &[x])?; }
            return self.t.apply(out, &[right])
        }
        let family = &self.t.el.module.families[&self.t.id("Refusal")];
        let is = |name: &str| family.named_constructor(name) == Some(id);
        Err(err(if is("turns") { "a side of this rule has an `if`, a `match` or a loop. A rule has a single expression on each side".into() }
            else if is("calls") { "a side of this rule calls a function that has its own native code".into() }
            else if is("buffers") { "a side of this rule uses a buffer. Operations on buffers stay in the order in which they are written".into() }
            else if is("no_operation") { "the left side of a rule is an operation on something, not a variable or a constant. The compiler looks for the left side and puts the right side in its place, so perhaps the two have to change places".into() }
            else if is("loose") {
                let k = self.literal(args[0])?.unwrap_or(0) as usize;
                format!("the left side of this rule doesn't mention `{}`, so where the compiler finds the left side, it doesn't know which value that is", names.get(k).unwrap_or(&"?"))
            } else { return Err(odd()) }))
    }

    /// A value of a type of plain data, written out with its constructors.
    fn data(&mut self, x: Local) -> Result<Local> {
        let y = self.t.whnf(x)?;
        if self.t.el.a.is_closed(y) && let Some(n) = self.literal(y)? { return self.t.number(n as usize) }
        let (head @ N::Global(id, _), args) = self.t.el.a.head_args(y) else { return Ok(x) };
        // A word stays as it was written. Its parts are a number and a proof.
        let Some(of) = self.t.el.module.built_by(id) else { return Ok(x) };
        if of == self.word { return Ok(x) }
        let mut out = self.t.put(head)?;
        for x in args { let x = self.data(x)?; out = self.t.apply(out, &[x])?; }
        Ok(out)
    }
}
