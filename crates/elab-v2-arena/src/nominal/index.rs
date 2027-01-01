use super::*;

impl Elab<'_, '_> {
    // Only a known clash rules out a constructor. A field variable or a
    // stuck computation is still a reachable index.
    pub(crate) fn known_index(&mut self, x: E, d: usize) -> Result<Option<KnownIndex>> {
        let x = self.a.whnf(self.module, x, d)?;
        Ok(match self.a.get(x) {
            Zero | Lit(0) => Some(KnownIndex::Zero),
            Succ(k) => Some(KnownIndex::Succ(k)),
            n @ (Lit(_) | Big(_)) => Some(KnownIndex::Succ(self.a.pred(n)?)),
            Global(id, ls) => self.module.built_by(id).and_then(|family| {
                let f = &self.module.families[&family];
                let k = (id - f.first_ctor) as usize;
                (f.params.is_empty() && f.members == 1 && f.indices == 0 && f.ctors[k].fields == 0
                    && f.ctors.iter().all(|c| c.fields == 0)).then_some(KnownIndex::Case { family, ls, k })
            }),
            _ => None,
        })
    }

    // The recursor still needs a checked minor for impossible constructors.
    // Unit at the motive level supplies a trivial impossible case.
    pub(crate) fn index_goal(&mut self, case: KnownIndex, goal: E, level: u32) -> Result<E> {
        if let KnownIndex::Case { family, ls, k } = case {
            let sort = self.a.put(Sort(level))?;
            let unit = self.a.put(Unit(level))?;
            let (goal, index) = (self.a.shift(goal, 2)?, self.a.put(Var(1))?);
            let up = self.a.levels.add(level, 1)?;
            return self.by_case((family, ls, k), sort, up, (goal, unit), index)
        }
        let nat = self.a.put(Nat)?;
        let sort = self.a.put(Sort(level))?;
        let unit = self.a.put(Unit(level))?;
        let (base, step) = if let KnownIndex::Succ(k) = case {
            (unit, self.a.abstract_vars(goal, &[k])?)
        } else {
            (goal, unit)
        };
        let step = self.a.shift(step, 1)?;
        let step = self.a.put(Lam(sort, step))?;
        let step = self.a.put(Lam(nat, step))?;
        let family = self.a.put(Lam(nat, sort))?;
        let base = self.a.shift(base, 2)?;
        let step = self.a.shift(step, 2)?;
        let index = self.a.put(Var(1))?;
        self.a.put(ElimNat(family, base, step, index))
    }

    // Take an enumeration apart: `hit` at constructor `k`, `miss` elsewhere.
    pub(crate) fn by_case(
        &mut self, (family, ls, k): (u32, u32, usize), motive: E, level: u32, (hit, miss): (E, E), index: E,
    ) -> Result<E> {
        let f = &self.module.families[&family];
        let ty = self.a.put(Global(family, ls))?;
        let motive = self.a.put(Lam(ty, motive))?;
        let rec = self.a.levels.rec(f.rec, ls, level)?;
        let rec = self.a.put(rec)?;
        let mut args = vec![motive];
        args.extend((0..f.ctors.len()).map(|j| if j == k { hit } else { miss }));
        args.push(index);
        self.a.apply(rec, &args)
    }

    pub(crate) fn guard_minor(&mut self, case: KnownIndex, goal: E, level: u32, lift: u32, index: E, value: E) -> Result<E> {
        if let KnownIndex::Case { family, ls, k } = case {
            let triv = self.a.put(Triv(level))?;
            // The index is the bound variable of the motive.
            let body = self.index_goal(case, goal, level)?;
            let body = self.a.sub(body, triv)?;
            let ty = self.a.put(Global(family, ls))?;
            let family_goal = self.a.put(Lam(ty, body))?;
            let family_goal = self.a.shift(family_goal, lift)?;
            let Lam(_, body) = self.a.get(family_goal) else { unreachable!() };
            return self.by_case((family, ls, k), body, level, (value, triv), index)
        }
        let nat = self.a.put(Nat)?;
        let triv = self.a.put(Triv(level))?;
        // Remove the unused scrutinee binder, leaving a family on Nat.
        let body = self.index_goal(case, goal, level)?;
        let body = self.a.sub(body, triv)?;
        let family = self.a.put(Lam(nat, body))?;
        let family = self.a.shift(family, lift)?;
        let (base, step) = match case {
            KnownIndex::Zero | KnownIndex::Case { .. } => (value, triv),
            KnownIndex::Succ(k) => {
                let k = self.a.shift(k, lift)?;
                (triv, self.a.abstract_vars(value, &[k])?)
            }
        };
        let k = self.a.put(Var(0))?;
        let under = self.a.shift(family, 1)?;
        let ih = self.a.put(App(under, k))?;
        let step = self.a.shift(step, 1)?;
        let step = self.a.put(Lam(ih, step))?;
        let step = self.a.put(Lam(nat, step))?;
        self.a.put(ElimNat(family, base, step, index))
    }

    pub(crate) fn branch(
        &mut self, rows: &Rows<'_>, ctor: Case<'_>, refined: Option<Refined>,
        goal: E, matrix: &mut Matrix<'_>, d: usize,
    ) -> Result<E> {
        let start = self.ctx.len();
        let pending = std::mem::take(&mut matrix.rebind);
        self.splits.push(Split { refined, depth: start, moved: pending.clone() });
        // The copies below take the place of the bindings they generalize.
        let children = (!pending.is_empty()).then(|| self.children.clone());
        for c in self.children.iter_mut().filter(|_| !pending.is_empty()) {
            let moved = |pos: usize| pending.binary_search(&pos).map_or(pos, |i| start + i);
            (c.field, c.ih) = (moved(c.field), moved(c.ih));
        }
        let mut target = goal;
        let moves = self.moved.len();
        for &pos in &pending {
            if self.facts.contains(&pos) { self.facts.push(self.ctx.len()) }
            self.moved.push((pos, self.ctx.len()));
            let head = self.a.whnf(self.module, target, d)?;
            let Pi(dom, cod) = self.a.get(head) else { return Err("expected dependent field".into()) };
            self.ctx.push((self.ctx[pos].0, dom));
            if self.module.record_info && let Some(sym) = self.ctx[pos].0 {
                self.inherit_ctx_span(pos, self.ctx.len() - 1, sym);
            }
            target = cod;
        }
        matrix.case.push(ctor.name.to_owned());
        let value = self.specialized_branch(rows, ctor, target, matrix, d, &pending)?;
        matrix.case.pop();
        self.moved.truncate(moves);
        self.facts.retain(|&i| i < start);
        matrix.rebind = pending;
        self.splits.pop();
        if let Some(children) = children { *self.children = children; }
        let value = self.a.bind(&self.ctx[start..], value)?;
        self.ctx.truncate(start);
        Ok(value)
    }

    /// Whether this is `P { a, .. }`, where `P` is a type with one constructor,
    /// and the type of the value.
    pub(crate) fn names_structure(&self, pat: s::PatId, ty: E) -> bool {
        let Pattern::Path(path, Some(ps)) = &self.ast[pat].kind else { return false };
        let Global(id, _) = self.a.head_of(ty) else { return false };
        let Some(family) = self.module.families.get(&id) else { return false };
        if family.ctors.len() != 1 || family.named_constructor(self.ast[path.last().unwrap().kind]).is_some() || !self.by_name(ps) { return false }
        let name = path.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
        self.module.denotes(&name, id)
    }

    /// Whether fields are written as `field := pattern` or `..`.
    pub(crate) fn by_name(&self, ps: &[s::PatId]) -> bool {
        ps.iter().any(|&p| matches!(self.ast[p].kind, Pattern::Field(..) | Pattern::Rest))
    }

    /// The patterns of a constructor in the order of its fields, where some are
    /// written `field := pattern` or `..`.
    pub(crate) fn in_order(&self, (ctor, labels): (&str, &[String]), fields: usize, ps: &[s::PatId]) -> Result<Vec<s::PatId>> {
        self.by_label((ctor, "field", labels), fields, ps)
    }

    /// The same for a constructor's fields or a tuple's parts, whichever `kind` says.
    pub(crate) fn by_label(&self, (ctor, kind, labels): (&str, &str, &[String]), fields: usize, ps: &[s::PatId]) -> Result<Vec<s::PatId>> {
        let mut found = vec![None; fields];
        let (mut named, mut rest) = (false, None);
        let ctor = if kind == "part" { "this tuple".to_owned() } else if ctor == "mk" { "this structure".to_owned() } else { format!("`{ctor}`") };
        for (i, &p) in ps.iter().enumerate() {
            let refuse = |message: String| Err(tactics::err(message).at(self.ast[p].span));
            let (at, pat) = match self.ast[p].kind {
                Pattern::Rest if i + 1 == ps.len() => { rest = Some(p); break }
                Pattern::Rest => return refuse(format!("`..` stands for all {kind}s that are left, so it comes last")),
                Pattern::Field(name, pat) => {
                    named = true;
                    let name = self.ast[name.kind];
                    let Some(at) = labels.iter().position(|l| l == name) else {
                        let own: Vec<_> = labels.iter().filter(|l| *l != "_").map(|l| format!("`{l}`")).collect();
                        return refuse(if own.is_empty() { format!("the {kind}s of {ctor} have no names. Write their patterns in order") }
                            else { format!("{ctor} has no {kind} `{name}`. It has {}", own.join(", ")) })
                    };
                    (at, pat)
                }
                _ if named => return refuse("a pattern without a name can't follow one with a name".into()),
                _ => (i, p),
            };
            let Some(place) = found.get_mut(at) else { return refuse(format!("{ctor} has no {kind} left for this pattern")) };
            if place.replace(pat).is_some() { return refuse(format!("`{}` has a pattern already", labels[at])) }
        }
        let missing: Vec<_> = (0..fields).filter(|&i| rest.is_none() && found[i].is_none()).map(|i| format!("`{}`", labels[i])).collect();
        if !missing.is_empty() {
            return Err(tactics::err(format!("this pattern leaves out {}. Write `..` at its end for all other {kind}s", missing.join(", "))))
        }
        Ok(found.into_iter().map(|p| p.or(rest).unwrap()).collect())
    }

    pub(crate) fn specialized_branch(
        &mut self, rows: &Rows<'_>, Case { name, labels, fields, ih, origin }: Case<'_>,
        goal: E, matrix: &mut Matrix<'_>, d: usize, pending: &[usize],
    ) -> Result<E> {
        self.a.tick(d)?;
        let rebound = self.ctx.len() - pending.len();
        let start = rebound - fields - ih;
        let mut selected = vec![];
        for row in rows.of(name) {
            self.a.tick(d)?;
            let mut row = row.clone();
            if !pending.is_empty() {
                for pos in row.columns.iter_mut().map(|c| &mut c.0)
                    .chain(row.bindings.iter_mut().map(|b| &mut b.0))
                {
                    if let Ok(i) = pending.binary_search(pos) { *pos = rebound + i; }
                }
            }
            let (pat, from) = match row.test {
                Some(Test::Path(pat)) => (pat, 0),
                Some(Test::Tuple(pat, from)) => (pat, from),
                Some(Test::Nat(n)) => {
                    if n > 0 { row.columns.insert(0, (start, Test::Nat(n - 1))); }
                    selected.push(row);
                    continue;
                }
                None | Some(Test::Each) => {
                    selected.push(row);
                    continue;
                }
            };
            let mut rest = None;
            let ordered;
            let parts = self.ordered.get(&pat).cloned();
            if self.module.record_info && let Some((family_id, ctor_id)) = origin {
                match &self.ast[pat].kind {
                    Pattern::Path(path, ps) => {
                        if name == "mk" && path.last().map(|n| self.ast[n.kind]) != Some("mk") {
                            self.note_path_global(path, family_id);
                        } else {
                            self.note_path_global(path, ctor_id);
                        }
                        if let Some(ps) = ps && self.module.families.get(&family_id).is_some_and(|f| f.eta) {
                            for &p in ps {
                                if let Pattern::Field(field_name, _) = self.ast[p].kind {
                                    self.note_member(field_name.span, family_id);
                                }
                            }
                        }
                    }
                    Pattern::Tuple(ps) if self.module.families.get(&family_id).is_some_and(|f| f.eta) => {
                        for &p in ps {
                            if let Pattern::Field(field_name, _) = self.ast[p].kind {
                                self.note_member(field_name.span, family_id);
                            }
                        }
                    }
                    _ => {}
                }
            }
            let ps = match &self.ast[pat].kind {
                Pattern::Path(_, Some(ps)) | Pattern::Tuple(ps) if parts.is_none() && self.by_name(ps) => {
                    ordered = self.in_order((name, labels), fields, ps).map_err(|e| e.at(self.ast[pat].span))?;
                    &ordered
                }
                Pattern::Path(_, ps) => ps.as_deref().unwrap_or_default(),
                // In `⟨x, hx, hy⟩` the last field is itself `⟨hx, hy⟩`.
                Pattern::Tuple(ps) => {
                    let ps = &parts.as_deref().unwrap_or(ps)[from..];
                    if fields > 0 && ps.len() > fields {
                        rest = Some((start + fields - 1, Test::Tuple(pat, from + fields - 1)));
                        &ps[..fields - 1]
                    } else {
                        ensure(ps.len() == fields, "pattern arity")?;
                        ps
                    }
                }
                _ => return Err("pattern".into()),
            };
            let arm = &matrix.arms[row.arm].kind;
            let separate = if arm.pat == pat { arm.ih.as_deref() } else { None };
            if let Some(hs) = separate {
                ensure(ps.len() == fields && hs.len() == ih, "IH arity")?;
            } else if rest.is_none() {
                ensure(ps.len() == fields || ps.len() == fields + ih, "pattern arity")?;
            }
            // Finish specializing this field before its dependent suffix.
            let pending_columns = row.columns.len();
            for (i, &p) in ps.iter().chain(separate.unwrap_or_default()).enumerate() {
                self.a.tick(d)?;
                match &self.ast[p].kind {
                    Pattern::Wild | Pattern::Rest => continue,
                    Pattern::Nat(n) if i < fields =>
                        row.columns.push((start + i, Test::Nat(natural(self.ast[*n])?))),
                    Pattern::Path(path, args) if path.len() == 1 => {
                        let name = path[0];
                        let sym = name.kind;
                        if args.is_none() && (i >= fields || (row.columns.is_empty()
                            && !self.field_constructor(self.ctx[start + i].1, self.ast[sym], d)?))
                        {
                            row.bindings.push((start + i, name));
                        } else {
                            ensure(i < fields, "expected IH binder")?;
                            row.columns.push((start + i, Test::Path(p)));
                        }
                    }
                    Pattern::Path(..) if i < fields => row.columns.push((start + i, Test::Path(p))),
                    Pattern::Tuple(_) if i < fields && self.only_value(p, self.ctx[start + i].1, d)? => continue,
                    Pattern::Tuple(_) if i < fields => row.columns.push((start + i, Test::Tuple(p, 0))),
                    _ => return Err("expected binder or constructor".into()),
                }
            }
            row.columns.extend(rest);
            row.columns.rotate_left(pending_columns);
            selected.push(row);
        }
        // Delay classification until earlier tests have specialized
        // the field carrier. Resolve all rows at the chosen column so
        // binders fall through into both branches.
        loop {
            let Some(first) = selected.first() else { return Err(self.missing_arm(matrix)?) };
            let Some(&(pos, _)) = first.columns.first() else { break };
            for row in &mut selected {
                if let Some(i) = row.columns.iter().position(|c| c.0 == pos)
                    && let Test::Path(pat) = row.columns[i].1
                    && let Pattern::Path(path, None) = &self.ast[pat].kind
                    && let [sym] = path.as_slice()
                    && !self.field_constructor(self.ctx[pos].1, self.ast[sym.kind], d)?
                {
                    row.columns.remove(i);
                    row.bindings.push((pos, *sym));
                }
            }
            if selected[0].columns.first().is_some_and(|c| c.0 == pos) { break }
        }
        let first = &selected[0];
        // Keep arithmetic heads intact for the tactic's own reducer.
        let goal = if matches!(self.ast[matrix.arms[first.arm].kind.body].kind, X::By(_)) {
            goal
        } else {
            // A name for a `∀` or a `∧`, as `Deriv(d, f, p)`, says more than what it stands for.
            let written = self.a.beta(goal)?;
            let shape = self.a.whnf(self.module, goal, d)?;
            // Also `(out: A, errors: B)` more than `A × B`.
            let named = self.a.part_names(self.module, written)?.is_some()
                || matches!(self.a.get(shape), Pi(..) | Sigma(..)) && matches!(self.a.head_of(written), Global(id, _) if self.module.names_type(id));
            // And a class relation such as `a ≈ b` or `a <= b` more than its unfolded instance body.
            if named || matches!(self.a.head_of(shape), Fst(_) | Snd(_)) || (written != shape && self.is_declared_relation(written)?) {
                written
            } else {
                shape
            }
        };
        // Test only what the first surviving row needs. Rows without
        // a test at this position fall through into every child, in order.
        if let Some(&(pos, _)) = first.columns.first() {
            for row in &mut selected {
                row.test = row.columns.iter().position(|c| c.0 == pos)
                    .map(|i| row.columns.remove(i).1);
            }
            let offset = (self.ctx.len() - pos) as u32;
            let x = self.a.put(Var(offset - 1))?;
            let ty = self.a.shift(self.ctx[pos].1, offset)?;
            self.order_rows(&selected, ty)?;
            let ty = self.a.whnf(self.module, ty, d)?;
            // Move the dependent suffix into the motive. Each minor
            // then receives fields at the refined types, and the result
            // is applied to the original fields in telescope order.
            let end = self.ctx.len();
            for i in pos + 1..end {
                if self.a.depends_on(self.ctx[i].1, (i - pos - 1) as u32, d)? {
                    let mut args = vec![];
                    let mut domains = vec![];
                    for j in i..end {
                        let lift = (end - j) as u32;
                        let dom = self.a.shift(self.ctx[j].1, lift)?;
                        domains.push(self.a.abstract_vars(dom, &args)?);
                        args.push(self.a.put(Var(lift - 1))?);
                    }
                    let mut target = self.a.abstract_vars(goal, &args)?;
                    for dom in domains.into_iter().rev() { target = self.a.put(Pi(dom, target))?; }
                    matrix.rebind = (i..end).collect();
                    let result = self.split((x, ty), selected, target, None, matrix, d)?;
                    matrix.rebind = vec![];
                    return self.a.apply(result, &args);
                }
            }
            return self.split((x, ty), selected, goal, None, matrix, d);
        }
        matrix.used[first.arm] = true;
        let mut names = heather_k1::hash::HashSet::default();
        let lets = self.lets.len();
        let mut aliased = vec![];
        // The generalized parameters have the constructor in their types, and
        // so have the goal and the measure.
        let all = self.measured.is_some() || !matrix.general.is_empty() || matrix.dependent || matrix.equation.is_some();
        let known = if all || first.bindings.iter().any(|b| self.split_at(matrix.first, b.0).is_some()) {
            self.standing(matrix.first)?
        } else { vec![] };
        for &(pos, name_node) in &first.bindings {
            let name = name_node.kind;
            ensure(first.bindings.len() == 1 || names.insert(name), "duplicate binder")?;
            if let Some(&Standing { value, ty, .. }) = known.iter().rev().find(|k| k.pos == pos) {
                let let_id = self.lets.len();
                self.lets.push((Some(name), self.ctx.len(), value, ty));
                self.record_binder_ty(name_node.span, ty);
                if self.module.record_info {
                    self.bind_let_span(let_id, name, name_node.span, true);
                }
                aliased.push(pos);
                continue
            }
            if self.ctx[pos].0.is_none() {
                self.ctx[pos].0 = Some(name);
                if self.resource_facts.is_some() {
                    let lift = (self.ctx.len() - pos) as u32;
                    let bty = self.a.shift(self.ctx[pos].1, lift)?;
                    self.record_binder_ty(name_node.span, bty);
                }
                if self.module.record_info {
                    self.bind_ctx_span(pos, name, name_node.span);
                }
                continue
            }
            // The value is a variable that keeps its own name as well.
            let lift = (self.ctx.len() - pos) as u32;
            let value = self.a.put(Var(lift - 1))?;
            let ty = self.a.shift(self.ctx[pos].1, lift)?;
            let let_id = self.lets.len();
            self.lets.push((Some(name), self.ctx.len(), value, ty));
            self.record_binder_ty(name_node.span, ty);
            if self.module.record_info {
                self.bind_let_span(let_id, name, name_node.span, true);
            }
            aliased.push(pos);
        }
        if all {
            for &Standing { pos, value, ty } in &known {
                let Some(name) = self.ctx[pos].0 else { continue };
                if first.bindings.iter().any(|b| b.1.kind == name) { continue }
                let let_id = self.lets.len();
                self.lets.push((Some(name), self.ctx.len(), value, ty));
                if self.module.record_info {
                    self.inherit_ctx_to_let(pos, let_id, name);
                }
            }
        }
        // The value is the constructor by now, so its equation is `C = C`.
        if let Some((eq_name, pos)) = matrix.equation && !first.bindings.iter().any(|b| b.1.kind == eq_name.kind) {
            let name = eq_name.kind;
            let (value, ty) = match known.iter().rev().find(|k| k.pos == pos) {
                Some(k) => (k.value, k.ty),
                None => { let lift = (self.ctx.len() - pos) as u32; (self.a.put(Var(lift - 1))?, self.a.shift(self.ctx[pos].1, lift)?) }
            };
            let (proof, says) = (self.a.put(Refl(ty, value))?, self.a.put(Id(ty, value, value))?);
            let let_id = self.lets.len();
            self.lets.push((Some(name), self.ctx.len(), proof, says));
            if self.module.record_info {
                self.bind_let_span(let_id, name, eq_name.span, true);
            }
        }
        let body = matrix.arms[first.arm].kind.body;
        let value = if let Some(known) = &mut matrix.known { known.next().unwrap() } else { self.generalized_arm(body, first, goal, matrix, d)? };
        matrix.leaves.push(value);
        self.lets.truncate(lets);
        for &(pos, name_node) in &first.bindings {
            if aliased.contains(&pos) { continue }
            self.ctx[pos].0 = None;
            if !self.a.parts.iter().any(|p| p.0 == pos) { self.a.parts.push((pos, name_node.kind)); }
        }
        Ok(value)
    }

    /// The value of an arm, as a function of what the match generalizes.
    pub(crate) fn generalized_arm(&mut self, body: Index, first: &Row, goal: E, matrix: &mut Matrix<'_>, d: usize) -> Result<E> {
        let start = self.ctx.len();
        let mut target = goal;
        let moves = self.moved.len();
        let children = (!matrix.general.is_empty()).then(|| self.children.clone());
        for (i, &(_, _, from)) in matrix.general.iter().enumerate() {
            for c in self.children.iter_mut() {
                if c.field == from { c.field = start + i }
                if c.ih == from { c.ih = start + i }
            }
        }
        for &(name, fact, from) in &matrix.general {
            let head = self.a.whnf(self.module,target,d)?;
            let Pi(dom, cod) = self.a.get(head) else { return Err("expected generalized motive".into()) };
            // The generalized parameter is still an outer binding, even
            // though its lambda follows the pattern fields in the minor.
            let shadowed = first.bindings.iter().any(|&(_, n)| Some(n.kind) == name);
            if fact { self.facts.push(self.ctx.len()) }
            self.moved.push((from, self.ctx.len()));
            self.ctx.push((name.filter(|_| !shadowed), dom));
            if self.module.record_info && let Some(sym) = name.filter(|_| !shadowed) {
                self.inherit_ctx_span(from, self.ctx.len() - 1, sym);
            }
            target = cod;
        }
        if matrix.written { target = self.a.beta(target)?; target = self.a.arms_taken(self.module, target, d)?; }
        let others = matches!(self.ast[matrix.arms[first.arm].kind.pat].kind, Pattern::Wild) && !matrix.case.is_empty() && matrix.arms[first.arm].kind.pat != s::PatId::WILD;
        let value = if others {
            matrix.others += 1;
            // An error inside a nested match can leave splits for fields
            // that won't exist in the next case covered by this wildcard.
            match self.tried(|el| el.arm_body(body, target, d))? {
                // Go on, to report all cases that fail. The hole is never used.
                Err(e) if !e.wants_more() => {
                    matrix.failed.push((matrix.case.join(", "), e));
                    self.a.fresh(self.ctx, target)
                }
                value => value,
            }
        } else { self.arm_body(body, target, d) };
        if let Some(children) = children { *self.children = children; }
        let mut value = value?;
        self.moved.truncate(moves);
        self.facts.retain(|&i| i < start);
        while self.ctx.len() > start {
            let (name, dom) = self.ctx.pop().unwrap();
            value = self.a.binder(Lam(dom, value), name)?;
        }
        Ok(value)
    }

    /// Whether `written` is a class relation (`a ≈ b`, `a <= b`, `a < b`, `a # b`),
    /// either as a class observation or as the function an instance names for one.
    fn is_declared_relation(&mut self, written: E) -> Result<bool> {
        let Global(id, _) = self.a.head_of(written) else { return Ok(false) };
        if self.module.observations.get(&id)
            .is_some_and(|&(fam, _)| self.module.families.get(&fam).is_some_and(|f| f.class))
        {
            return Ok(true);
        }
        if !self.module.names_type(id) { return Ok(false) }
        let App(f, _) = self.a.get(written) else { return Ok(false) };
        let App(rel, _) = self.a.get(f) else { return Ok(false) };
        let found = self.peeked(|el| {
            let Some(carrier) = el.related_type(rel)? else { return Ok(false) };
            for op in ["≈", "<=", "<", "#"] {
                if let Some(m) = el.declared_by(op, carrier)?
                    && matches!(el.a.head_of(m.f), Global(head, _) if head == id)
                {
                    return Ok(true);
                }
            }
            Ok(false)
        });
        match found {
            Ok(b) => Ok(b),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(false),
        }
    }
}
