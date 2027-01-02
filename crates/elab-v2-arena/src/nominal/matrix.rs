use super::*;

impl Elab<'_, '_> {
    // A constructor telescope has no let bindings. Parameters and earlier
    // fields shadow block names in both recursive fields and explicit results.
    pub(crate) fn family_head(&self, head: Index) -> Option<&str> {
        let head = match self.ast[head].kind {
            X::Universes(f, _) => f,
            _ => head,
        };
        let X::Path(path) = &self.ast[head].kind else { return None };
        let name = self.name(head)?;
        // `x ≈ y` is not about a type that is called `Same`.
        if self.has_declared() && self.written_approx(head) { return None }
        self.local(path[0].kind).is_none().then_some(name)
    }

    /// The head of `F<A>(x, y)`, its type arguments and its other arguments.
    pub(crate) fn applied(&self, mut i: Index) -> (Index, &[s::Node<s::Arg>], &[s::Node<s::Arg>]) {
        let (mut types, mut values) = (&[][..], &[][..]);
        if let X::Call(f, args) = &self.ast[i].kind { (i, values) = (*f, args) }
        if let X::Generic(f, args, _) = &self.ast[i].kind { (i, types) = (*f, args) }
        (i, types, values)
    }

    /// The `n` indices that a use of the family `h` ends with. Its parameters
    /// come first and never vary, so generic and instance ones may be left out.
    /// `known` holds the number of parameters and the types of the indices.
    pub(crate) fn family_indices(&mut self, i: Index, h: &s::Header, n: usize, known: Option<(usize, &[E])>) -> Result<Vec<E>> {
        let (head, types, values) = self.applied(i);
        let args: Vec<_> = types.iter().chain(values).map(|a| (a.kind.name.is_none(), a.kind.value)).collect();
        let generic = !types.is_empty();
        if let X::Universes(_, levels) = &self.ast[head].kind {
            ensure(levels.len() == h.universes.len(), "universe arity mismatch")?;
            for (j, &level) in levels.iter().enumerate() {
                let actual = self.level(level, 0)?;
                let expected = self.a.levels.put(k::LevelExpr::param(j as u16))?;
                self.a.levels.unify(actual, expected).map_err(|e| e.at(self.ast[level].span))?;
            }
        }
        let shown = [(true, true), (true, false), (false, true), (false, false)].into_iter()
            .filter(|&(types, _)| types || !generic)
            .map(|(types, insts)| h.params.iter().enumerate()
                .filter(|(_, p)| (types || !p.kind.generic) && (insts || p.kind.mode != Mode::Inst)).collect::<Vec<_>>())
            .find(|ps| ps.len() + n == args.len());
        let shown = shown.filter(|_| args.iter().all(|a| a.0)).ok_or("family arity")?;
        for (&(_, a), &(j, p)) in args.iter().zip(&shown) {
            // The parameters are fixed here, so `_` can only be one of them.
            ensure(
                matches!(self.ast[a].kind, X::Hole(None)) || self.name(a) == Some(self.ast[p.kind.name.kind])
                    && self.ctx.iter().rposition(|x| x.0 == Some(p.kind.name.kind)) == Some(j),
                "nonuniform parameters",
            )?;
        }
        let args = &args[shown.len()..];
        let Some((params, domains)) = known else {
            return args.iter().map(|&(_, a)| self.infer(a, 0).map(|x| x.0)).collect();
        };
        let mut t = self.a.put(Nat)?;
        for &domain in domains.iter().rev() { t = self.a.put(Pi(domain, t))? }
        t = self.a.shift(t, (self.ctx.len() - params) as u32)?;
        let mut out = vec![];
        for &(_, a) in args {
            let Pi(domain, rest) = self.a.get(t) else { return Err("family arity".into()) };
            let x = self.check(a, domain, 0)?;
            t = self.a.sub(rest, x)?;
            out.push(x);
        }
        Ok(out)
    }

    // Only the field's own constructors compete with bare binders once
    // the carrier is known. IHs bypass this test entirely.
    pub(crate) fn field_constructor(&mut self, mut ty: E, name: &str, d: usize) -> Result<bool> {
        let builtin = matches!(name, "Zero" | "Succ");
        if self.a.get(ty) == Nat { return Ok(builtin) }
        ty = self.a.whnf(self.module, ty, d)?;
        if self.a.get(ty) == Nat { return Ok(builtin) }
        while let App(f, _) = self.a.get(ty) {
            self.a.tick(d)?;
            ty = f;
        }
        let owns_ctor = |family: &Family| family.ctors.iter().any(|shape| shape.name == name);
        match self.a.get(ty) {
            Global(id, _) if self.module.families.contains_key(&id) =>
                Ok(owns_ctor(&self.module.families[&id])),
            // A type variable has no constructors.
            Var(_) => Ok(false),
            Pi(..) | Sigma(..) | Sort(_) | Unit(_) | Empty(_) | Id(..) | SEq(..) | Squash(_) => Ok(false),
            // A meta or stuck computation may later expose this
            // constructor. Counting it as a binder would lose a test. A type
            // that this module can't name doesn't count: it is loaded because
            // of another one, and then this source is read for that one again.
            _ if builtin || self.module.families.iter().any(|(&id, family)| owns_ctor(family) && self.module.denotes(&family.owner, id)) =>
                Err("ambiguous constructor pattern: specify the field type or rename the binder".into()),
            _ => Ok(false),
        }
    }

    // Record the scope of each field and IH, excluding the arm's constructor
    // head. A bare nested pattern may be a nullary constructor, so until
    // specialization establishes its carrier, conservatively allow shadowing.
    pub(crate) fn arm_scopes(&self, arms: &[s::Node<s::Arm>], scopes: &mut HashMap<SymId, Vec<Span>>) {
        let mut pending = Vec::new();
        for arm in arms {
            if let Pattern::Path(_, Some(fields)) | Pattern::Tuple(fields) = &self.ast[arm.kind.pat].kind {
                pending.extend_from_slice(fields);
            }
            pending.extend_from_slice(arm.kind.ih.as_deref().unwrap_or_default());
            while let Some(pat) = pending.pop() {
                match &self.ast[pat].kind {
                    Pattern::Path(_, Some(fields)) | Pattern::Tuple(fields) =>
                        pending.extend_from_slice(fields),
                    Pattern::Field(_, p) => pending.push(*p),
                    Pattern::Path(path, None) if path.len() == 1 =>
                        scopes.entry(path[0].kind).or_default().push(self.ast[arm.kind.body].span),
                    _ => {}
                }
            }
        }
    }

    // A path denotes a header binding only outside all inner scopes of
    // that symbol. Let bindings start after their own initializer.
    pub(crate) fn recursive_scopes(
        &self, arms: &[s::Node<s::Arm>], nodes: &[s::Node<X>],
    ) -> HashMap<SymId, Vec<Span>> {
        let mut scopes = HashMap::default();
        self.arm_scopes(arms, &mut scopes);
        for node in nodes {
            match &node.kind {
                X::Match(_, _, _, nested) => self.arm_scopes(nested, &mut scopes),
                X::If { capture: Some(name), yes, no, .. } => scopes.entry(name.kind).or_default()
                    .extend([yes, no].map(|&x| self.ast[x].span)),
                X::Lambda(params, body) => for p in params {
                    scopes.entry(p.kind.name.kind).or_default().push(self.ast[*body].span);
                },
                X::Block(stmts, _) => for &stmt in stmts {
                    let mut cur = stmt;
                    while let s::Stmt::Defer(inner) = self.ast[cur].kind { cur = inner; }
                    match self.ast[cur].kind {
                        s::Stmt::Bind { name, value, .. } => scopes.entry(name.kind).or_default()
                            .push(Span { start: self.ast[value].span.end, end: node.span.end }),
                        s::Stmt::For { capture, body, .. } => scopes.entry(capture.kind).or_default()
                            .push(self.ast[body].span),
                        _ => {}
                    }
                },
                _ => {}
            }
        }
        scopes
    }

    /// `match x { … }`, given its place in the source.
    pub(crate) fn cases(&mut self, i: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        self.cases_at(i, expected, d).map_err(|mut e| {
            // In `let ⟨a, b⟩ := x;` and `λ ⟨a, b⟩ => …`, the pattern comes first.
            if e.span.end == 0 && let X::Match(x, _, _, arms) = &self.ast[i].kind && let [arm] = &arms[..] && self.ast[arm.kind.pat].span.start <= self.ast[*x].span.start
                && let Some(other) = e.shown.as_ref().and_then(|text| text.strip_prefix(MISSING)?.strip_prefix(" for ")) {
                e.shown = Some(format!("this pattern doesn't fit {other}. Use a `match`, with an arm for each case").into());
                return e.at(self.ast[arm.kind.pat].span)
            }
            e
        })
    }

    pub(crate) fn cases_at(&mut self, i: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let ast = self.ast;
        let X::Match(scrutinee, names, annotation, arms) = &ast[i].kind else { unreachable!() };
        let (scrutinee, annotation) = (*scrutinee, *annotation);
        let equation = ast.equation(i);
        if let Some(name) = equation {
            let h = &ast[name.kind];
            if annotation.is_some() { return Err(tactics::err(format!("`match {h}: …` can't have a type after `as`. Leave out `as`, or `{h}: `")).at(name.span)) }
        }
        let apart = self.proving && ast.takes_apart(i);
        if !apart && let Some(found) = self.known_case(i, expected, d)? { return Ok(found) }
        if !apart && let X::Tuple(xs) = &self.ast[scrutinee].kind && xs.len() > 1
            && !arms.iter().any(|a| matches!(&self.ast[a.kind.pat].kind, Pattern::Tuple(ps) if self.by_name(ps)))
            && (arms.iter().any(|a| matches!(self.ast[a.kind.pat].kind, Pattern::Tuple(_)))
                || matches!(&arms[..], [a] if matches!(self.ast[a.kind.pat].kind, Pattern::Wild)))
        {
            ensure(names.is_empty() && annotation.is_none(), "a match on several values infers its motive")?;
            if let Some(name) = equation {
                return Err(tactics::err(format!("`match {}: …` takes one value. Match on the others inside the arms", ast[name.kind])).at(name.span))
            }
            let values = xs.iter().map(|&x| self.infer(x, d)).collect::<Result<Vec<_>>>()?;
            return self.several(scrutinee, &values, (None, false), arms, expected, d);
        }
        let (x, ty) = self.infer(scrutinee, d)?;
        if apart && let Some(found) = self.named_parts((x, ty), &arms[0].kind, expected, d)? { return Ok(found) }
        for arm in arms { self.order_parts(arm.kind.pat, ty)?; }
        let ty = self.a.whnf(self.module, ty, d)?;
        let name = equation;
        let expected = if name.is_some() { Some(self.match_goal(expected)?) } else { expected };
        if annotation.is_none() && let Some(goal) = expected
            && let Some((value, inside, bound)) = self.bind_values(&[(x, ty)], name, goal, true, false, d)?
        {
            let result = self.cases_of(scrutinee, value[0], (None, bound.written), names, arms, annotation, Some(inside), d);
            return Ok((self.unbind_values(result.map(|r| r.0), bound)?, goal))
        }
        self.cases_of(scrutinee, (x, ty), (name, false), names, arms, annotation, expected, d)
    }

    /// A match on a value. `equation` is a name for what each arm knows about
    /// it, if the value is a variable. `written` says that the goal has a call
    /// written out that goes on with this value.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn cases_of(
        &mut self, scrutinee: Index, (x, ty): (E, E), about: (Option<s::Name>, bool), names: &[s::Name], arms: &[s::Node<s::Arm>],
        annotation: Option<Index>, expected: Option<E>, d: usize,
    ) -> Result<(E, E)> {
        // A last arm that names the whole value, as `other => …`.
        if names.is_empty() && annotation.is_none() && arms.iter().all(|a| a.kind.ih.is_none())
            && let Some(last) = arms.last()
            && let Pattern::Path(path, None) = &self.ast[last.kind.pat].kind
            && let [name] = path.as_slice()
            && matches!(self.field_constructor(ty, self.ast[name.kind], d), Ok(false))
        {
            return self.several(scrutinee, &[(x, ty)], about, arms, expected, d);
        }
        let goal = self.match_goal(expected)?;
        // Abstract the selected telescope in context order. Each domain
        // may mention any earlier generalized parameter.
        let mut selected = vec![];
        for name in names {
            ensure(annotation.is_none() && expected.is_some(), "expected generalized goal")?;
            let (index, dom) = self.local(name.kind).ok_or("unknown generalizing local")?;
            ensure(self.a.get(x) != Var(index as u32) && self.visible(name.kind).is_none()
                && !selected.iter().any(|g: &General| g.index == index), "invalid generalizing local")?;
            selected.push(General { index, name: Some(name.kind), ty: dom, follows: false });
        }
        // Direct recursive calls may pass new accumulators. Only
        // abstract changed explicit arguments, so a named IH in an
        // ordinary match retains its original type. The parser appends
        // child expressions before their containing arm body. A written list
        // adds to these.
        if annotation.is_none() && expected.is_some()
            && let Some((h, target)) = self.function
            && h.params.len() <= u64::BITS as usize
            && target == scrutinee && h.params.len() == self.ctx.len() && h.params.len() > 1
            && let Var(parent) = self.a.get(x)
            && let Some(last) = arms.last()
        {
            let parent = h.params.len() - 1 - parent as usize;
            let mut changed = self.changed_parameters(h, parent, scrutinee, last.kind.body, arms)?;
            let named: Vec<_> = selected.iter().map(|g| h.params.len() - 1 - g.index).collect();
            if changed != 0 { for &i in &named { changed |= 1 << i } }
            for (i, p) in h.params.iter().enumerate() {
                if changed & (1 << i) != 0 && !named.contains(&i) {
                    selected.push(General { index: h.params.len() - 1 - i, name: Some(p.kind.name.kind), ty: self.ctx[i].1, follows: false });
                }
            }
        }
        // Whatever is known about the value should hold of its cases, and so on
        // for what is known about that.
        if annotation.is_none() && expected.is_some() && let Var(at) = self.a.get(x) {
            let n = self.ctx.len();
            let at = n - 1 - at as usize;
            let mut chosen: Vec<_> = selected.iter().map(|g| n - 1 - g.index).chain([at]).collect();
            for i in chosen.iter().min().unwrap() + 1..n {
                if i == at { continue }
                let (name, ty) = self.ctx[i];
                // A solved hole can mention what its solution doesn't.
                let ty = self.a.zonk(ty)?;
                let mut follows = false;
                for &j in &chosen { follows = follows || j < i && self.a.depends_on(ty, (i - j - 1) as u32, d)?; }
                if !follows { continue }
                if let Some(g) = selected.iter_mut().find(|g| n - 1 - g.index == i) { (g.ty, g.follows) = (ty, true); continue }
                selected.push(General { index: n - 1 - i, name, ty, follows });
                chosen.push(i);
            }
        }
        selected.sort_unstable_by_key(|g| std::cmp::Reverse(g.index));
        let (result, leaves) = self.with_general((scrutinee, (x, ty), goal, expected, annotation), about, arms, &selected, None, d)?;
        // What no arm uses is left out again. Otherwise a fact in scope would
        // change the term, and with it what the same `match` elsewhere is.
        if leaves.is_empty() || !selected.iter().any(|g| g.follows) || arms.iter().any(|a| a.kind.ih.is_some())
            || self.function.is_some_and(|(_, target)| target == scrutinee) && self.recursive_parent.is_some() { return Ok(result) }
        // The arms may have filled holes in all of these.
        let mut leaves = leaves.into_iter().map(|x| self.a.zonk(x)).collect::<Result<Vec<_>>>()?;
        let goal = self.a.zonk(goal)?;
        for g in &mut selected { g.ty = self.a.zonk(g.ty)?; }
        let mut used: Vec<_> = selected.iter().map(|g| !g.follows).collect();
        for &leaf in &leaves { self.mark_used(leaf, &mut used, d)?; }
        for i in (0..used.len()).rev() {
            // An earlier one is needed for the types of those that stay.
            for j in i + 1..used.len() {
                used[i] = used[i] || used[j] && self.a.depends_on(selected[j].ty, (selected[i].index - selected[j].index - 1) as u32, d)?;
            }
            let at = selected[i].index as u32;
            used[i] = used[i] || self.a.mentions(goal, at, d)?;
        }
        if used.iter().all(|&u| u) { return Ok(result) }
        for leaf in &mut leaves { *leaf = self.without_unused(*leaf, &used)?; }
        let selected: Vec<_> = selected.into_iter().zip(&used).filter(|(_, u)| **u).map(|(g, _)| g).collect();
        Ok(self.with_general((scrutinee, (x, ty), goal, expected, annotation), about, arms, &selected, Some(leaves), d)?.0)
    }

    /// Which of the arguments of a function its body mentions.
    pub(crate) fn mark_used(&mut self, mut x: E, used: &mut [bool], d: usize) -> Result<()> {
        for _ in 0..used.len() {
            let Lam(_, body) = self.a.get(x) else { return Err("expected generalized arm".into()) };
            x = body;
        }
        for (i, u) in used.iter_mut().rev().enumerate() { *u = *u || self.a.depends_on(x, i as u32, d)?; }
        Ok(())
    }

    /// A function without the arguments that it doesn't use.
    pub(crate) fn without_unused(&mut self, x: E, used: &[bool]) -> Result<E> {
        // Remove a run of unused hypotheses in one walk of the rest of
        // the arm. As for one unused hypothesis, Nat stands in for it
        // in any remaining domains. Keep the single substitution cached.
        if used.starts_with(&[false, false]) {
            let count = used.iter().take_while(|&&b| !b).count();
            let mut body = x;
            for _ in 0..count {
                let Lam(_, inside) = self.a.get(body) else { return Err("expected generalized arm".into()) };
                body = inside;
            }
            let body = self.without_unused(body, &used[count..])?;
            return self.a.instantiate(body, &vec![E::NAT; count])
        }
        let [first, rest @ ..] = used else { return Ok(x) };
        let Lam(dom, body) = self.a.get(x) else { return Err("expected generalized arm".into()) };
        let body = self.without_unused(body, rest)?;
        if !first { return self.a.sub(body, E::NAT) }
        let name = self.a.labelled(x);
        self.a.binder(Lam(dom, body), name)
    }

    /// A match whose arms are functions of what is `selected`, or that match
    /// with these arms.
    #[allow(clippy::type_complexity)]
    pub(crate) fn with_general(
        &mut self, (scrutinee, (x, ty), goal, expected, annotation): (Index, (E, E), E, Option<E>, Option<Index>), (equation, written): (Option<s::Name>, bool),
        arms: &[s::Node<s::Arm>], selected: &[General], known: Option<Vec<E>>, d: usize,
    ) -> Result<((E, E), Vec<E>)> {
        let mut general = vec![];
        let mut args = vec![];
        let mut domains = vec![];
        let mut varied = 0;
        for &General { index, name, ty: dom, .. } in selected {
            let lifted = self.a.shift(dom,index as u32+1)?;
            domains.push(self.a.abstract_vars(lifted,&args)?);
            args.push(self.a.put(Var(index as u32))?);
            let pos = self.ctx.len() - 1 - index;
            general.push((name, self.facts.contains(&pos), pos));
            if self.ctx.len() <= 64 { varied |= 1 << pos; }
        }
        let mut goal = goal;
        if !args.is_empty() {
            goal = self.a.abstract_vars(goal,&args)?;
            for dom in domains.into_iter().rev() { goal = self.a.put(Pi(dom,goal))?; }
        }
        let dependent = if let Var(i) = self.a.get(x) { let goal = self.a.zonk(goal)?; self.a.mentions(goal, i, d)? } else { false };
        let recursive = self.function.is_some_and(|(_, target)| target == scrutinee);
        let below = self.deep && recursive && annotation.is_none() && expected.is_some();
        if below { goal = self.with_below((x, ty), goal, d)?; }
        // Keep the common nondependent two-arm case allocation-free
        // with respect to the pattern matrix.
        if annotation.is_none() && self.a.get(ty) == Nat && self.a.get(goal) == Nat && known.is_none()
            && let [z, s] = arms
            && z.kind.ih.is_none() && s.kind.ih.is_none()
            && let Pattern::Path(zp, None) = &self.ast[z.kind.pat].kind
            && zp.len() == 1 && self.ast[zp[0].kind] == "Zero"
            && let Pattern::Path(sp, Some(ps)) = &self.ast[s.kind.pat].kind
            && sp.len() == 1 && self.ast[sp[0].kind] == "Succ" && ps.len() == 1
            && let Pattern::Path(path, None) = &self.ast[ps[0]].kind
            && let [pred] = path.as_slice()
            && !self.field_constructor(ty, self.ast[pred.kind], d)?
        {
            let base = self.arm_body(z.kind.body, goal, d)?;
            let motive = self.a.put(Lam(ty, goal))?;
            let k = self.a.put(Var(0))?;
            let ih = self.a.put(App(motive, k))?;
            let saved = self.children.len();
            self.nat_child(x, self.function.is_some_and(|(_, i)| i == scrutinee), 0);
            self.ctx.push((Some(pred.kind), ty));
            if self.module.record_info {
                self.bind_ctx_span(self.ctx.len() - 1, pred.kind, pred.span);
            }
            self.ctx.push((None, ih));
            let step = self.arm_body(s.kind.body, goal, d)?;
            self.children.truncate(saved);
            self.ctx.truncate(self.ctx.len() - 2);
            let step = self.a.put(Lam(ih, step))?;
            let step = self.a.binder(Lam(ty, step), Some(pred.kind))?;
            return Ok(((self.a.put(ElimNat(motive, base, step, x))?, goal), vec![]));
        }
        if args.is_empty() && !dependent && equation.is_none() && !self.proving { self.no_outer_value(scrutinee, arms)?; }
        let mut rows = vec![];
        for (i, arm) in arms.iter().enumerate() {
            let pat = arm.kind.pat;
            let test = match &self.ast[pat].kind {
                Pattern::Wild => {
                    ensure(i + 1 == arms.len() && arm.kind.ih.is_none(), "wildcard must be final")?;
                    None
                }
                Pattern::Nat(n) => {
                    ensure(arm.kind.ih.is_none(), "unexpected IH on literal")?;
                    Some(Test::Nat(natural(self.ast[*n])?))
                }
                Pattern::Path(..) => Some(Test::Path(pat)),
                Pattern::Tuple(_) => Some(Test::Tuple(pat, 0)),
                Pattern::Field(..) | Pattern::Rest => return Err(tactics::err("a pattern with a name stands inside the pattern of a constructor or of a tuple")),
            };
            rows.push(Row { arm: i, test, columns: vec![], bindings: vec![] });
        }
        let mut matrix = Matrix {
            arms, nat_motive: None, rebind: vec![], first: self.splits.len(), used: vec![false; arms.len()],
            general, varied, recursive, below, dependent, written, values: vec![],
            equation: self.place_of(x).and_then(|pos| Some((equation?, pos))),
            inferred: expected.is_none().then_some(goal),
            case: vec![], others: 0, failed: vec![], leaves: vec![], known: known.map(Vec::into_iter),
        };
        let mut result = self.split((x, ty), rows, goal, annotation, &mut matrix, d)?;
        matrix.all_proved()?;
        if below { result = self.a.put(Fst(result))?; }
        ensure(matrix.used.iter().all(|&u| u), "duplicate arm or unreachable pattern")?;
        let result = if args.is_empty() { (result, self.a.zonk(goal)?) } else { (self.a.apply(result, &args)?, expected.unwrap()) };
        Ok((result, matrix.leaves))
    }

    /// `ih` is this `match` for a smaller value. There, an arm that names the
    /// value would still get the one from outside, and not the smaller one.
    pub(crate) fn no_outer_value(&self, scrutinee: Index, arms: &[s::Node<s::Arm>]) -> Result<()> {
        let ast = self.ast;
        let named = |&p: &s::PatId| match &ast[p].kind { Pattern::Path(path, None) if let [n] = &path[..] => Some(ast[n.kind]), _ => None };
        let Some(result) = arms.iter().flat_map(|a| a.kind.ih.iter().flatten()).find_map(named) else { return Ok(()) };
        let (X::Path(path), Some(last)) = (&ast[strip_wrappers(ast, scrutinee)].kind, arms.last()) else { return Ok(()) };
        let [name] = path.as_slice() else { return Ok(()) };
        let nodes = &ast.exprs[scrutinee.0 as usize + 1..=last.kind.body.0 as usize];
        let scopes = self.recursive_scopes(arms, nodes);
        let Some(at) = nodes.iter().find(|x| refers_to(x, name.kind, &scopes)) else { return Ok(()) };
        let value = ast[name.kind];
        let call = match self.function {
            Some((h, target)) if target == scrutinee => format!("call `{}` itself", ast[h.name.kind]),
            _ => "make this a function that calls itself,".into(),
        };
        Err(tactics::err(format!("`{value}` is the value from outside this `match`, also in the recursive result `{result}`. \
            If you mean that one, name it before the `match`: `let whole := {value};`. \
            If you mean the value at this point, {call} instead of using `with ({result})`")).at(at.span))
    }

    /// Where the context has a value that is a variable.
    pub(crate) fn place_of(&self, x: E) -> Option<usize> {
        if let Var(i) = self.a.get(x) { Some(self.ctx.len() - 1 - i as usize) } else { None }
    }

    pub(crate) fn match_goal(&mut self, expected: Option<E>) -> Result<E> {
        if let Some(t) = expected { return Ok(t) }
        let level = self.a.levels.fresh(None)?;
        let sort = self.a.put(Sort(level))?;
        self.implicit(sort)
    }

    // Which parameters do the recursive calls in these arms change, apart
    // from the one the recursion descends on?
    pub(crate) fn changed_parameters(
        &self, h: &s::Header, parent: usize, scrutinee: Index, last: Index, arms: &[s::Node<s::Arm>],
    ) -> Result<u64> {
        let mut changed = 0u64;
        let nodes = if last == scrutinee { recursion::inside(self.ast, last) } else { &self.ast.exprs[scrutinee.0 as usize + 1..=last.0 as usize] };
        let scopes = self.recursive_scopes(arms, nodes);
        let refers_to = |id: Index, sym| refers_to(&self.ast[id], sym, &scopes)
            || matches!(&self.ast[id].kind, X::Path(path) if sym == h.name.kind && path.len() > 1 && self.is_own(path));
        for node in nodes {
            if let X::Call(f, args) = &node.kind && refers_to(*f, h.name.kind) {
                let (inputs, _) = self.recursive_inputs(h, args)?;
                for (i, (p, input)) in h.params.iter().zip(inputs).enumerate() {
                    if i != parent && matches!(p.kind.mode, Mode::Explicit | Mode::Mut)
                        && !input.is_some_and(|x| refers_to(strip_wrappers(self.ast, x), p.kind.name.kind))
                    {
                        changed |= 1 << i;
                    }
                }
            }
        }
        Ok(changed)
    }

    // The value among several that every recursive call takes a part of, which
    // the tests start with. Tests in another order could not give the result.
    pub(crate) fn descending(&self, positions: &[usize], arms: &[s::Node<s::Arm>]) -> Result<Option<usize>> {
        let (Some((h, scrutinee)), Some(last)) = (self.function, arms.last()) else { return Ok(None) };
        let nodes = &self.ast.exprs[scrutinee.0 as usize + 1..=last.kind.body.0 as usize];
        let is = |id: Index, sym| matches!(&self.ast[id].kind, X::Path(path) if path.len() == 1 && path[0].kind == sym);
        let calls: Vec<_> = nodes.iter().filter_map(|n| match &n.kind {
            X::Call(f, args) if is(*f, h.name.kind) => Some((n.span, args)),
            _ => None,
        }).collect();
        if calls.is_empty() { return Ok(None) }
        for (column, &pos) in positions.iter().enumerate() {
            let mut all = true;
            for &(span, args) in &calls {
                let arm = arms.iter().find(|a| {
                    let body = self.ast[a.kind.body].span;
                    body.start <= span.start && span.end <= body.end
                });
                let Some(Pattern::Tuple(ps)) = arm.map(|a| &self.ast[a.kind.pat].kind) else { all = false; break };
                let mut todo = match ps.get(column).map(|&p| &self.ast[p].kind) {
                    Some(Pattern::Path(_, Some(fields))) => fields.clone(),
                    _ => vec![],
                };
                let mut parts = vec![];
                while let Some(p) = todo.pop() {
                    match &self.ast[p].kind {
                        Pattern::Path(_, Some(fields)) | Pattern::Tuple(fields) => todo.extend(fields),
                        Pattern::Field(_, p) => todo.push(*p),
                        Pattern::Path(path, None) if let [name] = path.as_slice() => parts.push(name.kind),
                        _ => {}
                    }
                }
                let (inputs, _) = self.recursive_inputs(h, args)?;
                all &= inputs.get(pos).copied().flatten().is_some_and(|x| {
                    let mut x = strip_wrappers(self.ast, x);
                    // A part that is a function gives a part at each argument.
                    while let X::Call(f, _) = &self.ast[x].kind { x = strip_wrappers(self.ast, *f) }
                    parts.iter().any(|&p| is(x, p))
                });
            }
            if all { return Ok(Some(pos)) }
        }
        Ok(None)
    }

    // `match (a, b) { (p, q) => e, _ => f }` tests the values together, in
    // the order of the arms. A value that is not a local variable is bound
    // first, so every column of the matrix is a context position.
    pub(crate) fn several(
        &mut self, scrutinee: Index, xs: &[(E, E)], (equation, written): (Option<s::Name>, bool), arms: &[s::Node<s::Arm>], expected: Option<E>, d: usize,
    ) -> Result<(E, E)> {
        let goal = self.match_goal(expected)?;
        if let Some((xs, inner, bound)) = self.bind_values(xs, None, goal, expected.is_some(), true, d)? {
            let result = self.several_variables(scrutinee, &xs, (equation, written || bound.written), arms, expected.map(|_| inner), inner, d);
            return Ok((self.unbind_values(result, bound)?, self.a.zonk(goal)?))
        }
        Ok((self.several_variables(scrutinee, xs, (equation, written), arms, expected, goal, d)?, self.a.zonk(goal)?))
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn several_variables(
        &mut self, scrutinee: Index, xs: &[(E, E)], (equation, written): (Option<s::Name>, bool), arms: &[s::Node<s::Arm>], expected: Option<E>, inner: E, d: usize,
    ) -> Result<E> {
        let positions: Vec<_> = xs.iter().map(|x| self.place_of(x.0).unwrap()).collect();
        let shown = self.a.zonk(inner)?;
        let mut dependent = matches!(arms, [arm] if arm.kind.pat == s::PatId::WILD);
        for &(x, _) in xs { if let Var(i) = self.a.get(x) { dependent = dependent || self.a.mentions(shown, i, d)?; } }
        let mut rows = vec![];
        let (mut open, mut unsettled) = (vec![], None);
        for (i, arm) in arms.iter().enumerate() {
            ensure(arm.kind.ih.is_none(), "a match on several values has no separate hypotheses")?;
            let mut row = Row { arm: i, test: None, columns: vec![], bindings: vec![] };
            match &self.ast[arm.kind.pat].kind {
                // Alone, it stands for each constructor of each value.
                Pattern::Wild if arms.len() == 1 => row.columns.extend(positions.iter().map(|&pos| (pos, Test::Each))),
                Pattern::Wild => ensure(i + 1 == arms.len(), "wildcard must be final")?,
                pat => {
                    let ps = match pat {
                        _ if xs.len() == 1 => std::slice::from_ref(&arm.kind.pat),
                        Pattern::Tuple(ps) => ps,
                        _ => return Err("expected a pattern for each value".into()),
                    };
                    ensure(ps.len() == xs.len(), "pattern arity")?;
                    for (&p, &pos) in ps.iter().zip(&positions) {
                        match &self.ast[p].kind {
                            Pattern::Wild => {}
                            Pattern::Nat(n) => row.columns.push((pos, Test::Nat(natural(self.ast[*n])?))),
                            Pattern::Path(path, None) if let [name] = path.as_slice() => {
                                let ty = self.a.shift(self.ctx[pos].1, (self.ctx.len() - pos) as u32)?;
                                match self.field_constructor(ty, self.ast[name.kind], d) {
                                    Ok(false) => row.bindings.push((pos, *name)),
                                    Ok(true) => row.columns.push((pos, Test::Path(p))),
                                    // An earlier test may still settle the type.
                                    Err(e) => {
                                        row.columns.push((pos, Test::Path(p)));
                                        if i == 0 { open.push(pos); unsettled = Some(e); }
                                    }
                                }
                            }
                            Pattern::Path(..) => row.columns.push((pos, Test::Path(p))),
                            Pattern::Tuple(_) if self.only_value(p, self.ctx[pos].1, d)? => {}
                            Pattern::Tuple(_) => row.columns.push((pos, Test::Tuple(p, 0))),
                            Pattern::Field(..) | Pattern::Rest => return Err(tactics::err("a pattern with a name stands inside the pattern of a constructor or of a tuple")),
                        }
                    }
                }
            }
            rows.push(row);
        }
        let mut matrix = Matrix {
            arms, nat_motive: None, rebind: vec![], first: self.splits.len(), used: vec![false; arms.len()],
            general: vec![], varied: 0, below: false, dependent, written, values: if xs.len() > 1 { positions.clone() } else { vec![] }, equation: equation.map(|name| (name, positions[0])),
            recursive: self.function.is_some_and(|(_, target)| target == scrutinee),
            inferred: expected.is_none().then_some(inner),
            case: vec![], others: 0, failed: vec![], leaves: vec![], known: None,
        };
        let first = rows.first().and_then(|r| r.columns.iter().find(|c| !open.contains(&c.0))).map(|c| c.0);
        if let (None, Some(e)) = (first, unsettled) { return Err(e) }
        let first = if matrix.recursive && first.is_some() { self.descending(&positions, arms)?.or(first) } else { first };
        let result = if let Some(pos) = first {
            self.split_together(scrutinee, pos, rows, inner, &mut matrix, d)?
        } else {
            self.specialized_branch(&Rows::new(self.ast, rows), Case { name: "", labels: &[], fields: 0, ih: 0, origin: None }, inner, &mut matrix, d, &[])?
        };
        matrix.all_proved()?;
        ensure(matrix.used.iter().all(|&u| u), "duplicate arm or unreachable pattern")?;
        Ok(result)
    }

    // `x` with what is known about its holes.
    pub(crate) fn settled(&mut self, x: E) -> Result<E> {
        if !self.pending.is_empty() { self.resolve_known()?; }
        self.settle_inferred()?;
        self.link_universes()?;
        self.a.zonk(x)
    }

    // Split the first tested value. Whatever depends on it, and each argument
    // that a recursive call changes, moves into the motive.
    pub(crate) fn split_together(
        &mut self, scrutinee: Index, pos: usize, mut rows: Vec<Row>, goal: E, matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<E> {
        let end = self.ctx.len();
        let mut changed = 0;
        if matrix.recursive && matrix.inferred.is_none()
            && let Some((h, _)) = self.function && h.params.len() == end && end <= u64::BITS as usize
            && let Some(last) = matrix.arms.last()
        {
            changed = self.changed_parameters(h, pos, scrutinee, last.kind.body, matrix.arms)?;
        }
        // An arm of `Kind(o)` says what `o` is, so what comes after it and is about
        // `o` changes too.
        let ty = self.a.whnf(self.module, self.ctx[pos].1, d)?;
        let (head, args) = self.a.head_args(ty);
        let count = if let Global(id, _) = head { self.module.families.get(&id).map_or(0, |f| f.indices) } else { 0 };
        let indices: Vec<_> = args[args.len() - count.min(args.len())..].iter()
            .filter_map(|&x| if let Var(k) = self.a.get(x) { pos.checked_sub(1 + k as usize) } else { None }).collect();
        for i in 0..end {
            if i == pos { continue }
            for j in (0..i).filter(|&j| j == pos || j < 64 && changed & 1 << j != 0 || i > pos && indices.contains(&j)) {
                if self.a.depends_on(self.ctx[i].1, (i - j - 1) as u32, d)? {
                    ensure(i < 64, "too many parameters")?;
                    changed |= 1 << i;
                    break
                }
            }
        }
        for j in (0..pos).filter(|&j| j < 64 && changed & 1 << j != 0) {
            if self.a.depends_on(self.ctx[pos].1, (pos - j - 1) as u32, d)? { return Err("fixed recursive parameter depends on accumulator".into()) }
        }
        matrix.varied = changed;
        matrix.rebind = (0..end.min(64)).filter(|&i| changed & 1 << i != 0).collect();
        let (mut args, mut domains) = (vec![], vec![]);
        for &i in &matrix.rebind {
            let lift = (end - i) as u32;
            let dom = self.a.shift(self.ctx[i].1, lift)?;
            domains.push(self.a.abstract_vars(dom, &args)?);
            args.push(self.a.put(Var(lift - 1))?);
        }
        let mut target = if args.is_empty() { goal } else { self.a.abstract_vars(goal, &args)? };
        for dom in domains.into_iter().rev() { target = self.a.put(Pi(dom, target))?; }
        for row in &mut rows {
            row.test = row.columns.iter().position(|c| c.0 == pos).map(|i| row.columns.remove(i).1);
        }
        let lift = (end - pos) as u32;
        let x = self.a.put(Var(lift - 1))?;
        let ty = self.a.shift(self.ctx[pos].1, lift)?;
        self.order_rows(&rows, ty)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        matrix.below = self.deep && matrix.recursive && matrix.inferred.is_none();
        let below = matrix.below;
        if below { target = self.with_below((x, ty), target, d)?; }
        let mut result = self.split((x, ty), rows, target, None, matrix, d)?;
        if below { result = self.a.put(Fst(result))?; }
        matrix.rebind = vec![];
        self.a.apply(result, &args)
    }

    // A function can call itself on a part of a part, as in
    // `Cons(a, Cons(b, rest)) => f(rest)`. The hypotheses only cover the direct
    // parts, so such a function computes its results at all parts along with
    // its own. This is the type of both: the goal at `x`, and for each direct
    // part again the goal there and what lies below.
    pub(crate) fn with_below(&mut self, (x, ty): (E, E), goal: E, d: usize) -> Result<E> {
        let level = self.carrier_level(goal, d)?;
        let sort = self.a.put(Sort(level))?;
        let up = self.carrier_level(sort, d)?;
        let at = self.a.abstract_vars(goal, &[x])?;
        let at = self.a.put(Lam(ty, at))?;
        let sorts = self.a.put(Lam(ty, sort))?;
        let nothing = self.a.put(Unit(level))?;
        let below = if self.a.get(ty) == Nat {
            let (k, ih) = (self.a.put(Var(1))?, self.a.put(Var(1))?);
            let at = self.a.shift(at, 2)?;
            let at = self.a.put(App(at, k))?;
            let both = self.a.put(Sigma(at, ih))?;
            let step = self.a.put(Lam(sort, both))?;
            let step = self.a.put(Lam(ty, step))?;
            self.a.put(ElimNat(sorts, nothing, step, x))?
        } else {
            let (Global(id, ls), params) = self.a.head_args(ty) else { return Err("expected inductive".into()) };
            let family = self.module.families.get(&id).ok_or("unknown family")?;
            ensure(family.members == 1 && family.indices == 0 && !family.co, "expected recursive child")?;
            let rec = self.a.levels.rec(family.rec, ls, up)?;
            let rec = self.a.put(rec)?;
            let mut r = self.a.apply(rec, &params)?;
            r = self.a.put(App(r, sorts))?;
            for (k, shape) in family.ctors.iter().enumerate() {
                let start = self.ctx.len();
                let mut t = self.a.fields(self.module, family.first_ctor + k as u32, ls, &params)?;
                for _ in 0..shape.fields {
                    let Pi(dom, cod) = self.a.get(t) else { return Err("missing field".into()) };
                    self.ctx.push((None, dom));
                    t = cod;
                }
                for (i, &(pos, _, arity)) in shape.children.iter().enumerate() {
                    // The part, and the type below it, at the field's arguments.
                    let dom = self.a.shift(self.ctx[start + pos].1, (shape.fields + i - pos) as u32)?;
                    let tele = self.a.telescope(dom, arity)?;
                    let ih = self.a.bind_pi(&tele, sort)?;
                    self.ctx.push((None, ih));
                }
                let width = self.ctx.len() - start;
                let mut all = None;
                for (i, &(pos, _, arity)) in shape.children.iter().enumerate().rev() {
                    let dom = self.a.shift(self.ctx[start + pos].1, (width - pos) as u32)?;
                    let tele = self.a.telescope(dom, arity)?;
                    let mut part = self.a.put(Var((width - 1 - pos + arity) as u32))?;
                    let mut rest = self.a.put(Var((width - 1 - shape.fields - i + arity) as u32))?;
                    for j in (0..arity as u32).rev() {
                        let v = self.a.put(Var(j))?;
                        part = self.a.put(App(part, v))?;
                        rest = self.a.put(App(rest, v))?;
                    }
                    let at = self.a.shift(at, (width + arity) as u32)?;
                    let at = self.a.put(App(at, part))?;
                    let rest = self.a.shift(rest, 1)?;
                    let both = self.a.put(Sigma(at, rest))?;
                    let both = self.a.bind_pi(&tele, both)?;
                    all = Some(match all {
                        None => both,
                        Some(all) => { let all = self.a.shift(all, 1)?; self.a.put(Sigma(both, all))? }
                    });
                }
                let minor = self.a.bind(&self.ctx[start..], all.unwrap_or(nothing))?;
                self.ctx.truncate(start);
                r = self.a.put(App(r, minor))?;
            }
            self.a.put(App(r, x))?
        };
        let below = self.a.shift(below, 1)?;
        self.a.put(Sigma(goal, below))
    }

    // The value of an arm, together with the hypotheses of its constructor.
    pub(crate) fn pair_below(&mut self, both: E, value: E, ih: usize, d: usize) -> Result<E> {
        let Sigma(_, rest) = self.a.get(both) else { return Err("expected Sigma".into()) };
        let mut ty = self.a.sub(rest, value)?;
        let mut types = vec![];
        for i in (0..ih as u32).rev() {
            ty = self.a.whnf(self.module, ty, d)?;
            if i == 0 { break }
            types.push(ty);
            let Sigma(_, rest) = self.a.get(ty) else { return Err("expected Sigma".into()) };
            let v = self.a.put(Var(i))?;
            ty = self.a.sub(rest, v)?;
        }
        let mut all = if ih == 0 {
            let ty = self.a.whnf(self.module, ty, d)?;
            let Unit(level) = self.a.get(ty) else { return Err("expected Unit".into()) };
            self.a.put(Triv(level))?
        } else { self.a.put(Var(0))? };
        for (i, ty) in types.into_iter().rev().enumerate() {
            let v = self.a.put(Var(i as u32 + 1))?;
            all = self.a.put(Pair(ty, v, all))?;
        }
        self.a.put(Pair(both, value, all))
    }

    // Check an arm of a split that may also collect what lies below.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn collected(
        &mut self, rows: &Rows<'_>, ctor: Case<'_>, refined: Option<Refined>,
        goal: E, below: bool, matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<E> {
        if !below { return self.branch(rows, ctor, refined, goal, matrix, d) }
        let both = self.a.whnf(self.module, goal, d)?;
        let Sigma(goal, _) = self.a.get(both) else { return Err("expected Sigma".into()) };
        let value = self.branch(rows, ctor, refined, goal, matrix, d)?;
        self.pair_below(both, value, ctor.ih, d)
    }

    // Splitting a part whose results are at hand gives those of its own parts.
    pub(crate) fn part_children(&mut self, x: E, start: usize, parts: &[(usize, u16, usize)]) {
        let Var(i) = self.a.get(x) else { return };
        let pos = start - 1 - i as usize;
        let Some(parent) = self.children.iter().find(|c| c.field == pos && c.arity == 0 && c.below.is_some()).cloned() else { return };
        for (k, &(field, _, arity)) in parts.iter().enumerate() {
            let mut path = parent.below.clone().unwrap();
            path.extend(std::iter::repeat_n(true, k + 1));
            if k + 1 < parts.len() { path.push(false); }
            self.children.push(Child { field: start + field, arity, below: Some(path), ..parent });
        }
    }

    pub(crate) fn nat_child(&mut self, x: E, recursive: bool, varied: u64) {
        let n = self.ctx.len();
        if recursive && self.function.is_some_and(|(h, _)| h.params.len() == n)
            && let Var(index) = self.a.get(x)
        {
            self.children.push(Child {
                parameter: n - 1 - index as usize, field: n, ih: n + 1, varied, arity: 0, below: self.deep.then(Vec::new),
            });
        } else if self.deep {
            self.part_children(x, n, &[(0, 0, 0)]);
        }
    }

    /// Whether this is `()` for a value of `Unit`, which has no other.
    pub(crate) fn only_value(&mut self, pat: s::PatId, ty: E, d: usize) -> Result<bool> {
        Ok(matches!(&self.ast[pat].kind, Pattern::Tuple(ps) if ps.is_empty()) && matches!(self.a.whnf(self.module, ty, d)?, t if matches!(self.a.get(t), Unit(_))))
    }

    /// Refuse a pattern that can't be about a value of this type.
    pub(crate) fn fits_type(&mut self, pat: s::PatId, ty: E) -> Result<()> {
        let family = if let Global(id, _) = self.a.head_of(ty) { self.module.families.get(&id).map(|f| (id, f)) } else { None };
        let list = |f: &Family| f.named_constructor("Nil").is_some() && f.named_constructor("Cons").is_some();
        if !family.is_some_and(|(_, f)| list(f)) && self.ast.syntax.iter().any(|note| matches!(note, s::Surface::ListPattern(id, _) if *id == pat)) {
            let ty = self.format_local(ty, self.ctx.len());
            return Err(tactics::err(format!("`[…]` takes a list apart, and this is a `{ty}`")).at(self.ast[pat].span))
        }
        match &self.ast[pat].kind {
            Pattern::Path(path, _) if let [owner @ .., name] = path.as_slice() && !owner.is_empty() => {
                let owner = owner.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
                let of = family.filter(|&(id, _)| self.module.denotes(&owner, id));
                if of.is_none_or(|(_, f)| f.named_constructor(self.ast[name.kind]).is_none()) {
                    let ty = self.format_local(ty, self.ctx.len());
                    return Err(tactics::err(format!("`{owner}::{}` isn't a constructor of `{ty}`", self.ast[name.kind])).at(self.ast[pat].span))
                }
            }
            // With arguments it can't be a variable.
            Pattern::Path(path, Some(_)) if let [name] = path.as_slice() && let Some((_, family)) = family
                // The arms may be of any type that is defined together with this one.
                && !(family.first..family.first + family.members).any(|id| self.module.families[&id].named_constructor(self.ast[name.kind]).is_some())
                && !self.names_structure(pat, ty) => {
                let own: Vec<_> = family.ctors.iter().map(|c| if c.name == "mk" { format!("`{}::mk`", family.owner) } else { format!("`{}`", c.name) }).collect();
                let own = if own.is_empty() { String::new() } else { format!(". It has {}", own.join(", ")) };
                let ty = self.format_local(ty, self.ctx.len());
                return Err(tactics::err(format!("`{}` isn't a constructor of `{ty}`{own}", self.ast[name.kind])).at(self.ast[pat].span))
            }
            Pattern::Tuple(_) if !matches!(self.a.get(ty), Sigma(..)) && family.is_none_or(|(_, f)| f.ctors.len() != 1) => {
                let ty = self.format_local(ty, self.ctx.len());
                return Err(tactics::err(format!("this pattern takes a type with one constructor apart, and `{ty}` isn't one")).at(self.ast[pat].span))
            }
            _ => {}
        }
        Ok(())
    }

    /// How many constructors a type has.
    pub(crate) fn constructors(&self, ty: E) -> Option<usize> {
        match (self.a.get(ty), self.a.head_of(ty)) {
            (Nat, _) => Some(2),
            (Sigma(..), _) => Some(1),
            (_, Global(id, _)) => self.module.families.get(&id).map(|f| f.ctors.len()),
            _ => None,
        }
    }

    /// The constructor that built a value, the names of its fields, and the
    /// fields with their types.
    #[allow(clippy::type_complexity)]
    pub(crate) fn built(&mut self, x: E, ty: E) -> Result<Option<(String, Vec<String>, Vec<(E, E)>)>> {
        Ok(match self.a.get(x) {
            Zero => Some(("Zero".into(), vec![], vec![])),
            Succ(k) => Some(("Succ".into(), vec![], vec![(k, ty)])),
            Pair(_, a, b) if let Sigma(first, second) = self.a.get(ty) => {
                let second = self.a.sub(second, a)?;
                Some(("mk".into(), vec![], vec![(a, first), (b, second)]))
            }
            _ => {
                let ((ctor, args), (family, params)) = (self.a.head_args(x), self.a.head_args(ty));
                let (Global(ctor, _), Global(family, ls)) = (ctor, family) else { return Ok(None) };
                let Some(f) = self.module.families.get(&family) else { return Ok(None) };
                if f.co || !f.constructors().contains(&ctor) { return Ok(None) }
                let shape = &f.ctors[(ctor - f.first_ctor) as usize];
                let count = params.len() - f.indices;
                if args.len() != count + shape.fields { return Ok(None) }
                let mut rest = self.a.fields(self.module, ctor, ls, &params[..count])?;
                let mut fields = vec![];
                for &x in &args[count..] {
                    let Pi(dom, cod) = self.a.get(rest) else { return Err("missing field".into()) };
                    fields.push((x, dom));
                    rest = self.a.sub(cod, x)?;
                }
                Some((shape.name.clone(), shape.labels.clone(), fields))
            }
        })
    }

    pub(crate) fn order_rows(&mut self, rows: &[Row], ty: E) -> Result<()> {
        for row in rows {
            if let Some(Test::Tuple(pat, 0)) = row.test { self.order_parts(pat, ty)?; }
        }
        Ok(())
    }

    pub(crate) fn split(
        &mut self, (x, ty): (E, E), mut rows: Vec<Row>, goal: E, annotation: Option<Index>,
        matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<E> {
        self.a.tick(d)?;
        let below = std::mem::take(&mut matrix.below);
        for row in &mut rows {
            if let Some(Test::Path(pat)) = row.test && self.names_structure(pat, ty) { row.test = Some(Test::Tuple(pat, 0)); }
            match row.test {
                Some(Test::Nat(_)) => ensure(self.a.get(ty) == Nat, "numeric pattern requires Nat")?,
                Some(Test::Path(pat) | Test::Tuple(pat, _)) => self.fits_type(pat, ty)?,
                _ => {}
            }
        }
        let rows = Rows::new(self.ast, rows);
        if self.a.get(ty) == Nat {
            // Every specialization of a constant Nat motive is Nat, even
            // under the step binders. Share the closed lambda across splits.
            let constant = annotation.is_none() && self.a.get(goal) == Nat;
            let motive = if constant {
                if let Some(m) = matrix.nat_motive { m } else {
                    let m = self.a.put(Lam(ty, goal))?;
                    matrix.nat_motive = Some(m);
                    m
                }
            } else if let Some(i) = annotation {
                let level = self.carrier_level(goal, d)?;
                let sort = self.a.put(Sort(level))?;
                let pi = self.a.put(Pi(ty, sort))?;
                self.check(i, pi, d)?
            } else {
                let body = if matrix.inferred == Some(goal) {
                    self.a.shift(goal, 1)?
                } else {
                    self.a.abstract_vars(goal, &[x])?
                };
                self.a.put(Lam(ty, body))?
            };
            let (base_ty, ih, expected) = if constant {
                (goal, goal, goal)
            } else {
                let result = self.a.put(App(motive, x))?;
                self.equate(result, goal)?;
                let zero = self.a.put(Zero)?;
                let base = self.a.put(App(motive, zero))?;
                let k = self.a.put(Var(0))?;
                let lifted = self.a.shift(motive, 1)?;
                let ih = self.a.put(App(lifted, k))?;
                let k = self.a.put(Var(1))?;
                let succ = self.a.put(Succ(k))?;
                let lifted = self.a.shift(motive, 2)?;
                (base, ih, self.a.put(App(lifted, succ))?)
            };
            let zero = self.a.put(Zero)?;
            let zero = self.refined(x, self.ctx.len(), zero, None);
            let base = self.collected(&rows, Case { name: "Zero", labels: &[], fields: 0, ih: 0, origin: None }, zero, base_ty, below, matrix, d + 1)?;
            let saved = self.children.len();
            self.nat_child(x, matrix.recursive && annotation.is_none(), matrix.varied);
            let k = self.a.put(Var(1))?;
            let succ = self.a.put(Succ(k))?;
            let succ = self.refined(x, self.ctx.len(), succ, None);
            self.ctx.push((None, ty));
            self.ctx.push((None, ih));
            let step = self.collected(&rows, Case { name: "Succ", labels: &[], fields: 1, ih: 1, origin: None }, succ, expected, below, matrix, d + 1)?;
            self.children.truncate(saved);
            self.ctx.truncate(self.ctx.len() - 2);
            let step = self.a.bind_arm(&[(None, ty), (None, ih)], self.ctx.len(), step)?;
            return self.a.put(ElimNat(motive, base, step, x));
        }
        // The built-in pair. The variables of a loop are one.
        if let (Sigma(first, second), None) = (self.a.get(ty), annotation) {
            let body = if matrix.inferred == Some(goal) { self.a.shift(goal, 1)? } else { self.a.abstract_vars(goal, &[x])? };
            let motive = self.a.put(Lam(ty, body))?;
            let result = self.a.put(App(motive, x))?;
            self.equate(result, goal)?;
            let start = self.ctx.len();
            self.ctx.push((None, first));
            let (second, v) = (self.a.shift(second, 1)?, self.a.put(Var(0))?);
            let second = self.a.supply(self.module, second, v)?;
            self.ctx.push((None, second));
            let (whole, u) = (self.a.shift(ty, 2)?, self.a.put(Var(1))?);
            let value = self.a.put(Pair(whole, u, v))?;
            let lifted = self.a.shift(motive, 2)?;
            let expected = self.a.put(App(lifted, value))?;
            let refined = self.refined(x, start, value, None);
            let minor = self.collected(&rows, Case { name: "mk", labels: &[], fields: 2, ih: 0, origin: None }, refined, expected, below, matrix, d + 1)?;
            let minor = self.a.bind_arm(&self.ctx[start..], start, minor)?;
            self.ctx.truncate(start);
            let (fst, snd) = (self.a.put(Fst(x))?, self.a.put(Snd(x))?);
            return self.a.apply(minor, &[fst, snd])
        }
        // `match h {}`, where `h` is a contradiction.
        if rows.rows.is_empty() && matches!(self.a.get(ty), Empty(_)) {
            let body = self.a.shift(goal, 1)?;
            let motive = self.a.put(Lam(ty, body))?;
            return self.a.put(ElimEmpty(motive, x))
        }
        let (Global(id, ls), args) = self.a.head_args(ty) else {
            return Err("expected inductive".into());
        };
        let family = self.module.families.get(&id).ok_or("unknown family")?;
        ensure(!family.co && args.len() >= family.indices, "expected inductive")?;
        let (params, indices) = args.split_at(args.len() - family.indices);
        let level = self.carrier_level(goal, d)?;
        let mut r = if family.eta {
            None
        } else {
            let rec = self.a.levels.rec(family.rec, ls, level)?;
            let rec = self.a.put(rec)?;
            Some(self.a.apply(rec, params)?)
        };
        let members = family.first..family.first + family.members;
        let annotations = match &annotation {
            Some(i) => match &self.ast[*i].kind {
                X::Tuple(ms) if ms.len() == family.members as usize => ms.as_slice(),
                _ if family.members == 1 => std::slice::from_ref(i),
                _ => return Err("expected one motive per member".into()),
            },
            None => &[],
        };
        // The variable can keep its name if nothing here depends on it or on
        // its indices. Then it also keeps the type that it was declared with.
        let mut follows = family.indices == 0 || annotation.is_some();
        for &e in indices.iter().chain([&x]) {
            if let Var(i) = self.a.get(e) { follows |= self.a.depends_on(goal, i, d)?; }
        }
        if annotation.is_none() && family.members == 1 && indices.len() == 1 && !below
            && matrix.inferred != Some(goal)
            && let Some(case @ KnownIndex::Case { .. }) = self.known_index(indices[0], d)?
            && let Some(value) = self.split_case((x, ty), case, &rows, goal, matrix, d)?
        {
            return Ok(value)
        }
        let mut targets = indices.to_vec();
        targets.push(x);
        let mut impossible = vec![false; family.ctors.len()];
        let split = if annotation.is_none() && family.members == 1 && indices.len() == 1
            && let Some(case) = self.known_index(indices[0], d)?
        {
            for (j, skip) in impossible.iter_mut().enumerate() {
                let ctor = family.first_ctor + j as u32;
                let mut t = self.a.fields(self.module, ctor, ls, params)?;
                while let Pi(_, cod) = self.a.get(t) { t = cod }
                let App(_, index) = self.a.get(t) else { return Err("missing index".into()) };
                *skip = self.known_index(index, d)?.is_some_and(|other| case.clashes(other));
            }
            impossible.contains(&true).then_some(case)
        } else { None };
        let alone = family.members > 1 && annotation.is_none() && !self.folds_all(&rows, matrix.arms, id, ty)?;
        let mut motives = vec![];
        for (j, member) in members.clone().enumerate() {
            let count = self.module.families[&member].indices;
            let mut domains = self.a.index_domains(self.module, member, ls, params, count)?;
            let f = self.a.put(Global(member, ls))?;
            let target = self.a.apply(f, params)?;
            let mut target = self.a.shift(target, count as u32)?;
            for i in (0..count as u32).rev() {
                let v = self.a.put(Var(i))?;
                target = self.a.put(App(target, v))?;
            }
            domains.push((None, target));
            let motive = if let Some(&i) = annotations.get(j) {
                let mut ty = self.a.put(Sort(level))?;
                for &(_, dom) in domains.iter().rev() {
                    ty = self.a.put(Pi(dom, ty))?;
                }
                self.check(i, ty, d)?
            } else {
                let body = if let Some(case) = split {
                    self.index_goal(case, goal, level)?
                } else if member == id && matrix.inferred != Some(goal) {
                    self.a.abstract_vars(goal, &targets)?
                } else if alone && member != id {
                    self.a.put(Unit(level))?
                } else {
                    self.a.shift(goal, count as u32 + 1)?
                };
                self.a.bind(&domains, body)?
            };
            if member == id {
                let result = self.a.apply(motive, &targets)?;
                self.equate(result, goal)?;
            }
            motives.push(motive);
            if let Some(head) = r { r = Some(self.a.put(App(head, motive))?); }
        }
        for (j, member) in members.enumerate() {
            let f = &self.module.families[&member];
            for (k, shape) in f.ctors.iter().enumerate() {
                let ctor = f.first_ctor + k as u32;
                let (n, ih) = (shape.fields, shape.children.len());
                let start = self.ctx.len();
                let t = self.a.fields(self.module, ctor, ls, params)?;
                let t = self.push_fields(t, n)?;
                self.push_children(&shape.children, start, &motives, params.len())?;
                // A top-level split of a parameter makes each
                // direct recursive field available via its checked IH.
                let saved = self.children.len();
                if matrix.recursive && self.function.is_some_and(|(h, _)| h.params.len() == start)
                    && let Var(index) = self.a.get(x) && (family.members == 1 || alone && member == id)
                    && annotation.is_none() && family.indices == 0 && !family.co
                {
                    let parameter = start - 1 - index as usize;
                    for (index, &(pos, _, arity)) in shape.children.iter().enumerate().filter(|(_, c)| family.first + c.1 as u32 == id) {
                        self.children.push(Child {
                            parameter, varied: matrix.varied, field: start + pos, ih: start + n + index, arity,
                            below: self.deep.then(Vec::new),
                        });
                    }
                } else if self.deep && family.members == 1 && family.indices == 0 {
                    self.part_children(x, start, &shape.children);
                }
                let mut value = self.a.put(Global(ctor, ls))?;
                value = self.a.apply(value, params)?;
                value = self.a.shift(value, (n + ih) as u32)?;
                for i in (ih..ih+n).rev() {
                    let field = self.a.put(Var(i as u32))?;
                    value = self.a.put(App(value, field))?;
                }
                let result = self.a.shift(t, ih as u32)?;
                let refined = (member == id && follows).then(|| self.refined(x, start, value, (family.indices != 0).then_some(result))).flatten();
                let minor = if split.is_some() && impossible[k] || alone && member != id {
                    self.a.put(Triv(level))?
                } else if let Some(case) = split
                    && let App(_, index) = self.a.get(t)
                    && self.known_index(index, d)?.is_none()
                {
                    // An unknown index may take either shape. Type-check
                    // the reachable arm, then guard its value by the same
                    // elimination as the motive.
                    let lift = (n + ih) as u32;
                    let expected = self.a.shift(goal, lift)?;
                    let value = self.branch(&rows, Case { name: &shape.name, labels: &shape.labels, fields: n, ih, origin: Some((member, ctor)) }, refined, expected, matrix, d + 1)?;
                    let index = self.a.shift(index, ih as u32)?;
                    self.guard_minor(case, goal, level, lift, index, value)?
                } else {
                    let expected = self.specialize(motives[j], start, result, params.len(), value)?;
                    self.collected(&rows, Case { name: &shape.name, labels: &shape.labels, fields: n, ih, origin: Some((member, ctor)) }, refined, expected, below, matrix, d + 1)?
                };
                self.children.truncate(saved);
                let minor = self.a.bind_arm(&self.ctx[start..], start, minor)?;
                self.ctx.truncate(start);
                let Some(head) = r else {
                    // The motive at the rebuilt constructor converts by eta.
                    let mut result = minor;
                    for field in 0..n {
                        let proj = self.a.put(Global(id + 2 + field as u32, ls))?;
                        let proj = self.a.apply(proj, params)?;
                        let value = self.a.put(App(proj, x))?;
                        result = self.a.put(App(result, value))?;
                    }
                    return Ok(result);
                };
                r = Some(self.a.put(App(head, minor))?);
            }
        }
        let r = self.a.apply(r.ok_or("missing constructor")?, indices)?;
        self.a.put(App(r, x))
    }

    /// Whether these arms are one recursion over all types that are defined
    /// together with this one. Then an arm uses a hypothesis, and the others
    /// need arms too. Any other `match` has the arms of its own type alone.
    pub(crate) fn folds_all(&mut self, rows: &Rows<'_>, arms: &[s::Node<s::Arm>], id: u32, ty: E) -> Result<bool> {
        let own = &self.module.families[&id];
        let mut other = None;
        for row in &rows.rows {
            if arms[row.arm].kind.ih.is_some() { return Ok(true) }
            let Some(Test::Path(pat)) = row.test else { continue };
            let Pattern::Path(path, ps) = &self.ast[pat].kind else { continue };
            let name = self.ast[path.last().unwrap().kind];
            let shape = own.block().find_map(|id| self.module.families[&id].ctors.iter().find(|c| c.name == name));
            if let (Some(shape), Some(ps)) = (shape, ps) && ps.len() > shape.fields { return Ok(true) }
            if own.named_constructor(name).is_none() { other = Some((pat, name)); }
        }
        let Some((pat, name)) = other else { return Ok(false) };
        let own: Vec<_> = own.ctors.iter().map(|c| format!("`{}`", c.name)).collect();
        let ty = self.format_local(ty, self.ctx.len());
        Err(tactics::err(format!("`{name}` isn't a constructor of `{ty}`. It has {}. The types that are defined together with it need arms only if one uses a hypothesis (`with`)",
            own.join(", "))).at(self.ast[pat].span))
    }

    pub(crate) fn push_fields(&mut self, mut t: E, count: usize) -> Result<E> {
        for _ in 0..count {
            let Pi(dom, cod) = self.a.get(t) else { return Err("missing field".into()) };
            self.ctx.push((None, dom));
            t = cod;
        }
        Ok(t)
    }

    // The induction hypotheses of a constructor with its fields at `start`.
    pub(crate) fn push_children(
        &mut self, children: &[(usize, u16, usize)], start: usize, motives: &[E], params: usize,
    ) -> Result<()> {
        for &(pos, child, arity) in children {
            let offset = (self.ctx.len() - start - pos) as u32;
            let mut dom = self.a.shift(self.ctx[start + pos].1, offset)?;
            let mut v = self.a.put(Var(offset - 1 + arity as u32))?;
            for i in (0..arity).rev() {
                let Pi(a, b) = self.a.get(dom) else { return Err("missing child domain".into()) };
                self.ctx.push((None, a));
                dom = b;
                let x = self.a.put(Var(i as u32))?;
                v = self.a.put(App(v, x))?;
            }
            let mut ty = self.specialize(motives[child as usize], start, dom, params, v)?;
            for _ in 0..arity {
                ty = self.a.put(Pi(self.ctx.pop().unwrap().1, ty))?;
            }
            self.ctx.push((None, ty));
        }
        Ok(())
    }

    // Split a value whose index is one constructor `k` of an enumeration. The
    // motive asks for the goal at `k` and for nothing elsewhere, so the goal
    // can speak about the value at its own type. A constructor that takes its
    // index as a field is split on that field too: in the arm, the field is
    // `k`. `None` leaves an index of any other form to the general split.
    pub(crate) fn split_case(
        &mut self, (x, ty): (E, E), case: KnownIndex, rows: &Rows<'_>, goal: E,
        matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<Option<E>> {
        let KnownIndex::Case { family: cases, ls: case_ls, k } = case else { return Ok(None) };
        let (Global(id, ls), args) = self.a.head_args(ty) else { return Ok(None) };
        let module = self.module;
        let family = &module.families[&id];
        let (&index, params) = args.split_last().ok_or("missing index")?;
        // How each constructor gives its index.
        enum Place { Here, Elsewhere, Field(usize) }
        let mut places = vec![];
        for (j, shape) in family.ctors.iter().enumerate() {
            let mut t = self.a.fields(module, family.first_ctor + j as u32, ls, params)?;
            while let Pi(_, cod) = self.a.get(t) { t = cod }
            let App(_, index) = self.a.get(t) else { return Err("missing index".into()) };
            places.push(match self.a.get(index) {
                Var(i) if (i as usize) < shape.fields => Place::Field(shape.fields - 1 - i as usize),
                _ => match self.known_index(index, d)? {
                    Some(other) if case.clashes(other) => Place::Elsewhere,
                    Some(_) => Place::Here,
                    None => return Ok(None),
                }
            });
        }
        let level = self.carrier_level(goal, d)?;
        let sort = self.a.put(Sort(level))?;
        let unit = self.a.put(Unit(level))?;
        let triv = self.a.put(Triv(level))?;
        let enumeration = self.a.put(Global(cases, case_ls))?;
        let count = module.families[&cases].ctors.len();
        let constructor = module.families[&cases].first_ctor;
        let head = self.a.put(Global(id, ls))?;
        let head = self.a.apply(head, params)?;
        // λ i y. (match i { k => λ y. goal, _ => λ _. Unit })(y)
        let motive = {
            let at = |s: &mut Self, i: E, lift: u32| { let h = s.a.shift(head, lift)?; s.a.put(App(h, i)) };
            let var = self.a.put(Var(0))?;
            let here = at(self, var, 1)?;
            let to_sort = self.a.put(Pi(here, sort))?;
            let up = self.carrier_level_in(enumeration, to_sort, d)?;
            let to_sort = self.a.put(Lam(enumeration, to_sort))?;
            let rec = self.a.levels.rec(module.families[&cases].rec, case_ls, up)?;
            let mut all = self.a.put(rec)?;
            let shifted = self.a.shift(to_sort, 2)?;
            all = self.a.put(App(all, shifted))?;
            for c in 0..count {
                let c_value = self.a.put(Global(constructor + c as u32, case_ls))?;
                let dom = at(self, c_value, 0)?;
                let body = if c == k { self.a.abstract_vars(goal, &[x])? } else { unit };
                let f = self.a.put(Lam(dom, body))?;
                let f = self.a.shift(f, 2)?;
                all = self.a.put(App(all, f))?;
            }
            let (i, y) = (self.a.put(Var(1))?, self.a.put(Var(0))?);
            let all = self.a.apply(all, &[i, y])?;
            let dom = at(self, var, 1)?;
            let body = self.a.put(Lam(dom, all))?;
            self.a.put(Lam(enumeration, body))?
        };
        let rec = self.a.levels.rec(family.rec, ls, level)?;
        let mut r = self.a.put(rec)?;
        r = self.a.apply(r, params)?;
        r = self.a.put(App(r, motive))?;
        for (j, (shape, place)) in family.ctors.iter().zip(places).enumerate() {
            let ctor = family.first_ctor + j as u32;
            let (n, ih) = (shape.fields, shape.children.len());
            let start = self.ctx.len();
            let fields = self.a.fields(module, ctor, ls, params)?;
            // The constructor in the context of all fields and hypotheses.
            let built = |s: &mut Self, known: Option<(usize, E)>| -> Result<E> {
                let mut value = s.a.put(Global(ctor, ls))?;
                value = s.a.apply(value, params)?;
                value = s.a.shift(value, (n + ih) as u32)?;
                for i in 0..n {
                    let field = match known {
                        Some((f, e)) if f == i => e,
                        _ => s.a.put(Var((n + ih - 1 - i) as u32))?,
                    };
                    value = s.a.put(App(value, field))?;
                }
                Ok(value)
            };
            let arm = |s: &mut Self, value: E, result: E, known: Option<Refined>, matrix: &mut Matrix<'_>| -> Result<E> {
                let result = s.a.shift(result, ih as u32)?;
                let refined = s.refined(x, start, value, Some(result));
                let expected = s.a.abstract_vars(goal, &[x])?;
                let expected = s.a.put(Lam(ty, expected))?;
                let expected = s.a.shift(expected, (n + ih) as u32)?;
                let Lam(_, expected) = s.a.get(expected) else { unreachable!() };
                let expected = s.a.sub(expected, value)?;
                let before = s.splits.len();
                s.splits.extend(known.map(|known| Split { refined: Some(known), depth: start + n + ih, moved: vec![] }));
                let body = s.branch(rows, Case { name: &shape.name, labels: &shape.labels, fields: n, ih, origin: Some((id, family.first_ctor + j as u32)) }, refined, expected, matrix, d + 1)?;
                s.splits.truncate(before);
                Ok(body)
            };
            let minor = match place {
                Place::Here | Place::Elsewhere => {
                    let result = self.push_fields(fields, n)?;
                    self.push_children(&shape.children, start, &[motive], params.len())?;
                    let body = if matches!(place, Place::Here) {
                        let value = built(self, None)?;
                        arm(self, value, result, None, matrix)?
                    } else { triv };
                    self.a.bind(&self.ctx[start..], body)?
                }
                Place::Field(f) => {
                    let rest = self.push_fields(fields, f + 1)?;
                    let after = self.ctx.len();
                    // What the minor gives once the index is at hand.
                    let result = self.push_fields(rest, n - f - 1)?;
                    self.push_children(&shape.children, start, &[motive], params.len())?;
                    let value = built(self, None)?;
                    let result = self.a.shift(result, ih as u32)?;
                    let mut whole = self.specialize(motive, start, result, params.len(), value)?;
                    for &(_, dom) in self.ctx[after..].iter().rev() { whole = self.a.put(Pi(dom, whole))?; }
                    self.ctx.truncate(after);
                    let up = self.carrier_level(whole, d)?;
                    let var = self.a.put(Var(0))?;
                    let family_goal = self.a.abstract_vars(whole, &[var])?;
                    let family_goal = self.a.put(Lam(enumeration, family_goal))?;
                    let rec = self.a.levels.rec(module.families[&cases].rec, case_ls, up)?;
                    let mut all = self.a.put(rec)?;
                    all = self.a.put(App(all, family_goal))?;
                    for c in 0..count {
                        let known = self.a.put(Global(constructor + c as u32, case_ls))?;
                        let rest = self.a.sub(rest, known)?;
                        let rest = self.a.shift(rest, 1)?;
                        let result = self.push_fields(rest, n - f - 1)?;
                        self.push_children(&shape.children, start, &[motive], params.len())?;
                        let body = if c == k {
                            let value = built(self, Some((f, known)))?;
                            let field = Refined { pos: start + f, value: known, ty: None };
                            arm(self, value, result, Some(field), matrix)?
                        } else { triv };
                        let body = self.a.bind(&self.ctx[after..], body)?;
                        self.ctx.truncate(after);
                        all = self.a.put(App(all, body))?;
                    }
                    let all = self.a.put(App(all, var))?;
                    self.a.bind(&self.ctx[start..], all)?
                }
            };
            self.ctx.truncate(start);
            r = self.a.put(App(r, minor))?;
        }
        let r = self.a.put(App(r, index))?;
        Ok(Some(self.a.put(App(r, x))?))
    }

    // The level of `ty` below a binder of type `dom`.
    pub(crate) fn carrier_level_in(&mut self, dom: E, ty: E, d: usize) -> Result<u32> {
        self.ctx.push((None, dom));
        let level = self.carrier_level(ty, d);
        self.ctx.pop();
        level
    }

    // `value` stands for the variable `x` of a context of `depth`.
    pub(crate) fn refined(&self, x: E, depth: usize, value: E, ty: Option<E>) -> Option<Refined> {
        let Var(i) = self.a.get(x) else { return None };
        Some(Refined { pos: depth - 1 - i as usize, value, ty })
    }

    // Which of the splits from `first` on put a constructor at a position.
    pub(crate) fn split_at(&self, first: usize, mut pos: usize) -> Option<usize> {
        (first..self.splits.len()).rev().find(|&i| {
            let split = &self.splits[i];
            if let Some(&before) = pos.checked_sub(split.depth).and_then(|j| split.moved.get(j)) { pos = before; }
            split.refined.is_some_and(|r| r.pos == pos)
        })
    }

    // The constructors that the splits from `first` on found, in the present
    // context. A later split may have taken a field of one apart, or have moved
    // something it mentions, so this goes from the last split to the first.
    pub(crate) fn standing(&mut self, first: usize) -> Result<Vec<Standing>> {
        let here = self.ctx.len();
        // What the entries at some positions became, and where.
        let (mut new, mut place) = (HashMap::default(), HashMap::<usize, usize>::default());
        let mut found = vec![];
        for split in self.splits[first..].iter().rev() {
            for (j, &pos) in split.moved.iter().enumerate() {
                let copy = split.depth + j;
                let value = match new.get(&copy) { Some(&value) => value, None => self.a.put(Var((here - 1 - copy) as u32))? };
                new.insert(pos, value);
                place.insert(pos, place.get(&copy).copied().unwrap_or(copy));
            }
            let Some(r) = split.refined else { continue };
            let pos = place.get(&r.pos).copied().unwrap_or(r.pos);
            let value = self.a.transport(r.value, split.depth, here, &new)?;
            let ty = match r.ty {
                Some(ty) => self.a.transport(ty, split.depth, here, &new)?,
                None => self.a.shift(self.ctx[pos].1, (here - pos) as u32)?,
            };
            new.insert(r.pos, value);
            found.push(Standing { pos, value, ty });
        }
        found.reverse();
        Ok(found)
    }

    /// The pattern that no arm has. The splits of this match lead to it.
    #[cold]
    pub(crate) fn missing_arm(&mut self, matrix: &Matrix<'_>) -> Result<Box<Error>> {
        let known = self.standing(matrix.first)?;
        let pattern = if matrix.values.is_empty() { known.first().map_or("_".into(), |k| self.a.pattern_of(self.module, k.value)) } else {
            let parts: Vec<_> = matrix.values.iter()
                .map(|&pos| known.iter().find(|k| k.pos == pos).map_or("_".into(), |k| self.a.pattern_of(self.module, k.value))).collect();
            format!("({})", parts.join(", "))
        };
        let mut e: Box<Error> = MISSING.into();
        e.shown = Some(format!("{MISSING} for `{pattern}`").into());
        Ok(e)
    }

    pub(crate) fn specialize(&mut self, motive: E, start: usize, ty: E, params: usize, value: E) -> Result<E> {
        let (_, args) = self.a.head_args(ty);
        let m = self.a.shift(motive, (self.ctx.len() - start) as u32)?;
        let m = self.a.apply(m, args.get(params..).ok_or("missing parameters")?)?;
        self.a.put(App(m, value))
    }

}
