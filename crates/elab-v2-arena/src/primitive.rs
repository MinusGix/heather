use super::*;

// Builtin names and their argument counts.
const ARITIES: &[(&str, usize)] = &[
    ("Type", 0), ("Unit", 0), ("Triv", 0), ("Empty", 0), ("False", 0), ("SEmpty", 0), ("Nat", 0), ("ℕ", 0), ("Zero", 0),
    ("Succ", 1), ("Squash", 1), ("Squash::mk", 1), ("UnsquashEmpty", 1), ("Pi", 1), ("Sigma", 1),
    ("Add", 2), ("Mul", 2), ("Le", 2), ("Lt", 2), ("ElimEmpty", 2), ("ElimSEmpty", 2),
    ("J", 3), ("j", 3), ("ElimSquash", 3), ("Id", 3), ("SEq", 3),
];

const LATER: &str = ". It is declared further down, and only what is above can be used. \
    Functions that call each other have to stand next to each other, and so do such theorems";

/// A name that means something in every file, until a declaration in scope takes it.
pub(super) fn is_builtin(name: &str) -> bool { ARITIES.iter().any(|p| p.0 == name) }

#[cold]
fn unresolved(name: &str, got: usize, from_register: bool) -> Box<Error> {
    let plural = |n: usize| if n == 1 { "" } else { "s" };
    // Refl and SRefl also accept no argument when the goal is known.
    if matches!(name, "Refl" | "SRefl") {
        return tactics::err(if got == 0 { format!("`{name}()` needs a known equality goal") }
            else { format!("`{name}` takes at most 1 argument, got {got}") })
    }
    if let Some(&(_, want)) = ARITIES.iter().find(|p| p.0 == name) {
        return tactics::err(format!("`{name}` takes {want} argument{}, got {got}", plural(want)))
    }
    if name == s::rules::SIDES {
        return tactics::err(if from_register { "`register rule` needs `import native::optimize::rules;`" }
            else { "a `rule theorem` needs `import native::optimize::rules;`" })
    }
    if name == declared::DIAMOND { return tactics::err(format!("`{name}` has no meaning here. It is the symbol of a parameter, as in `op as {name}: A → A → A`")) }
    let mut message = format!("unknown name `{name}`");
    if let Some((home, owner)) = name.rfind("Mk").map(|i| (&name[..i], &name[i + 2..]))
        && (home.is_empty() || home.ends_with("::")) && owner.starts_with(char::is_uppercase)
    {
        message.push_str(&format!(". The constructor of a struct `{home}{owner}` is `{home}{owner}::mk`"));
        return tactics::err(message)
    }
    if name.eq_ignore_ascii_case("refl") { message.push_str(". Write `Refl()` for a proof by computation"); }
    else if let Some((known, _)) = ARITIES.iter().find(|p| p.0.len() > 1 && p.0.eq_ignore_ascii_case(name)) {
        message.push_str(&format!(". Did you mean `{known}`?"));
    }
    tactics::err(message)
}

impl Elab<'_, '_> {
    /// Whether something with this name follows in the file.
    pub(super) fn comes_later(&self, name: &str) -> bool {
        let Some((own, _)) = self.naming else { return false };
        let headers = || self.ast.decls.iter().enumerate().filter_map(|(i, d)| match &d.kind.item {
            s::Item::Fn(h, ..) | s::Item::Theorem(h, ..) | s::Item::Axiom(h, ..) | s::Item::Inductive(h, ..) | s::Item::Struct(h, ..) => Some((s::DeclId(i as u32), h.name)),
            _ => None,
        });
        let Some(at) = headers().find(|h| h.1.kind == own).map(|h| h.1.span.start) else { return false };
        let ends = |long: &str, short: &str| long.strip_suffix(short).is_some_and(|rest| rest.is_empty() || rest.ends_with("::"));
        headers().filter(|h| h.1.span.start > at).any(|(id, n)| {
            let full = Module::qualifier(self.ast, id).iter().chain([&n]).map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
            ends(&full, name) || ends(name, &full)
        })
    }

    #[inline(never)]
    pub(super) fn primitive(&mut self, name: &str, args: &[s::Node<s::Arg>], levels: Option<Vec<u32>>, span: s::Span, d: usize) -> Result<(E, E)> {
        let l = match (name, levels.as_deref()) {
            (_, None) => 0,
            ("Empty" | "SEmpty" | "Unit" | "Triv", Some([l])) => *l,
            _ => return Err("universe arity mismatch".into()),
        };
        let (x, t) = match (name, args) {
            ("Type", []) => (Sort(0), Sort(1)),
            ("Unit", []) => (Unit(l), Sort(l)),
            ("Triv", []) => (Triv(l), Unit(l)),
            ("Empty" | "⊥" | "False", []) => (Empty(l), Sort(l)),
            ("SEmpty", []) => (SEmpty(l), Sort(l)),
            ("Squash", [a]) => {
                let (ty, level) = self.ty(a.kind.value, d)?;
                (Squash(ty), Sort(level))
            }
            ("Squash::mk", [a]) => {
                let (x, ty) = self.infer(a.kind.value, d)?;
                (MkSquash(ty, x), Squash(ty))
            }
            ("UnsquashEmpty", [a]) => {
                let (x, ty) = self.infer(a.kind.value, d)?;
                let ty = self.a.whnf(self.module, ty, d)?;
                let Squash(empty) = self.a.get(ty) else { return Err("expected Squash".into()) };
                return Ok((self.a.put(UnsquashEmpty(x))?, empty));
            }
            ("J", [m, b, p]) | ("j", [p, m, b]) => {
                let (p, t) = self.infer(p.kind.value, d)?;
                let t = self.a.whnf(self.module, t, d)?;
                let Id(a, x, y) = self.a.get(t) else { return Err("expected Id proof".into()) };
                let dom = self.a.shift(a, 1)?;
                let lhs = self.a.shift(x, 1)?;
                let var = self.a.put(Var(0))?;
                let path = self.a.put(Id(dom, lhs, var))?;
                let level = self.a.levels.fresh(None)?;
                let sort = self.a.put(Sort(level))?;
                let cod = self.a.put(Pi(path, sort))?;
                let family = self.a.put(Pi(a, cod))?;
                let m = self.check(m.kind.value, family, d)?;
                let refl = self.a.put(Refl(a, x))?;
                let base = self.a.apply(m, &[x, refl])?;
                let b = self.check(b.kind.value, base, d)?;
                return Ok((self.a.put(J(m, b, p))?, self.a.apply(m, &[y, p])?));
            }
            ("ElimEmpty" | "ElimSEmpty", [m, p]) => {
                let (p, empty) = self.infer(p.kind.value, d)?;
                let empty = self.a.whnf(self.module, empty, d)?;
                ensure(matches!((name, self.a.get(empty)),
                    ("ElimEmpty", Empty(_)) | ("ElimSEmpty", SEmpty(_))), "expected empty type")?;
                let level = self.a.levels.fresh(None)?;
                let sort = self.a.put(Sort(level))?;
                let family = self.a.put(Pi(empty, sort))?;
                let m = self.check(m.kind.value, family, d)?;
                (if name == "ElimEmpty" { ElimEmpty(m, p) } else { ElimSEmpty(m, p) }, App(m, p))
            }
            ("ElimSquash", [m, b, p]) => {
                let (p, t) = self.infer(p.kind.value, d)?;
                let t = self.a.whnf(self.module, t, d)?;
                let Squash(a) = self.a.get(t) else { return Err("expected Squash".into()) };
                let level = self.a.levels.fresh(None)?;
                let sort = self.a.put(Sort(level))?;
                let family = self.a.put(Pi(t, sort))?;
                let m = self.check(m.kind.value, family, d)?;
                let var = self.a.put(Var(0))?;
                let dom = self.a.shift(a, 1)?;
                let packed = self.a.put(MkSquash(dom, var))?;
                let lifted = self.a.shift(m, 1)?;
                let out = self.a.put(App(lifted, packed))?;
                let out = self.a.put(Squash(out))?;
                let step = self.a.put(Pi(a, out))?;
                let b = self.check(b.kind.value, step, d)?;
                (ElimSquash(m, b, p), Squash(self.a.put(App(m, p))?))
            }
            ("Not", _) => return Err("define Not in scope to use ¬".into()),
            ("AnonCtor", _) => return Err("`⟨…⟩` needs a type here that says what it builds".into()),
            ("Same", _) => return Err("define Same in scope to use ≈".into()),
            ("Array", _) => return Err("`[A; n]` is an `Array<A, n>`. `import std::data::vec::array;` has it".into()),
            ("Add" | "Mul" | "Le" | "Lt", [x, y]) => {
                let i = match name { "Add" => 0, "Mul" => 1, "Le" => 2, _ => 3 };
                if i >= 2 { return self.nat_operation(i, x.kind.value, y.kind.value, d) }
                // Nested applications of this unshadowed primitive have
                // identical lexical resolution. Traverse them iteratively.
                let ops = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?;
                let op = self.a.put(Global(ops[i],0))?;
                let mut stack = vec![None,Some(y.kind.value),Some(x.kind.value)];
                let mut values = vec![];
                while let Some(next) = stack.pop() {
                    self.a.tick(d)?;
                    if let Some(j) = next {
                        if let X::Call(f,args) = &self.ast[j].kind && self.name(*f) == Some(name)
                            && let [a,b] = args.as_slice() && a.kind.name.is_none() && b.kind.name.is_none() {
                            stack.extend([None,Some(b.kind.value),Some(a.kind.value)]);
                        } else { values.push(self.check(j,E::NAT,d)?); }
                    } else {
                        let b = values.pop().unwrap();
                        let a = values.pop().unwrap();
                        values.push(self.a.apply(op,&[a,b])?);
                    }
                }
                return Ok((values.pop().unwrap(), E::NAT));
            }
            ("Nat" | "ℕ", []) => (Nat, Sort(0)),
            ("Zero", []) => (Zero, Nat),
            ("Succ", [a]) => {
                let n = self.a.put(Nat)?;
                (Succ(self.check(a.kind.value, n, d)?), Nat)
            }
            ("Id", [a, b, c]) => {
                return self.identity(Some(a.kind.value), b.kind.value, c.kind.value, d);
            }
            ("SEq", [a, b, c]) => {
                let (ty, l) = self.ty(a.kind.value, d)?;
                (SEq(ty, self.check(b.kind.value, ty, d)?, self.check(c.kind.value, ty, d)?), Sort(l))
            }
            ("SRefl", [a]) => {
                let (x, t) = self.infer(a.kind.value, d)?;
                (SRefl(t, x), SEq(t, x, x))
            }
            ("Refl", [a]) => {
                let (x, t) = self.infer(a.kind.value, d)?;
                (Refl(t, x), Id(t, x, x))
            }
            ("Pi" | "Sigma", [a]) => {
                let X::Lambda(ps, b) = &self.ast[a.kind.value].kind else {
                    return Err("expected family".into());
                };
                let n = self.ctx.len();
                let l = self.params(ps, d)?;
                let (mut t, r) = self.ty(*b, d)?;
                for &(x, a) in self.ctx[n..].iter().rev() {
                    t = self.a.binder(if name == "Pi" { Pi(a, t) } else { Sigma(a, t) }, x)?;
                }
                self.locals.retain(|&i| i < n);
                self.ctx.truncate(n);
                let level = self.a.levels.max(l, r)?;
                return Ok((t, self.a.put(Sort(level))?));
            }
            _ => {
                let from_register = name == s::rules::SIDES
                    && self.ast.decls.iter().any(|d| d.span == span
                        && matches!(&d.kind.item, s::Item::Fn(h, _, body) if self.ast[h.name.kind] == "rules" && matches!(self.ast[*body].kind, s::Expr::By(_))));
                let mut e = self.module.unknown_sign(name).map_or_else(|| unresolved(name, args.len(), from_register), tactics::err);
                if self.comes_later(name) {
                    e.message.push_str(LATER);
                }
                return Err(e)
            }
        };
        Ok((self.a.put(x)?, self.a.put(t)?))
    }
}
