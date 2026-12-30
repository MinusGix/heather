use heather_k1::hash::{HashMap, HashSet};
use super::*;
use k1_arena::Tag;

#[derive(Clone, Default)]
pub(crate) struct Index {
    previous: Option<(s::DeclId, s::Span)>,
    start: usize,
    count: usize,
    rules: HashMap<u32, Vec<u32>>,
}

impl Index {
    // The K1DB driver feeds the same AST one root at a time. Namespace
    // children share that AST. A new file starts a fresh local index.
    pub(crate) fn begin(&mut self, ast: &s::Ast<'_>, count: usize) {
        let Some(&first) = ast.roots.first() else {
            return;
        };
        // Nothing was published since: the driver tries this root again.
        let id = (first, ast[first].span);
        if self.previous == Some(id) && self.count == count { return }
        self.count = count;
        let continued = self.previous.is_some_and(|(id, span)| {
            span.end <= ast[first].span.start
                && ast
                    .decls
                    .get(id.0 as usize)
                    .is_some_and(|d| d.span == span && !matches!(d.kind.item, s::Item::Import(..)))
        });
        if !continued {
            self.rules.clear();
            self.start = count;
        }
        let last = *ast.roots.last().unwrap();
        self.previous = Some((last, ast[last].span));
    }

    pub(crate) fn publish(&mut self, db: &k1_arena::Arena, id: u32, ty: k1_arena::ExprId) {
        let mut node = db.view(ty).unwrap();
        while node.tag == Tag::Pi {
            let body = node.children().nth(1).unwrap();
            node = db.view(body).unwrap();
        }
        let mut index = |mut n: k1_arena::Node| {
            while n.tag == Tag::App {
                let head = n.children().next().unwrap();
                n = db.view(head).unwrap();
            }
            if n.tag == Tag::Const {
                let bucket = self.rules.entry(n.operands[0]).or_default();
                if bucket.last() != Some(&id) {
                    bucket.push(id)
                }
            }
        };
        if node.tag == Tag::Id {
            for x in node.children().skip(1) {
                index(db.view(x).unwrap())
            }
        } else {
            index(node)
        }
    }

    fn relevant(&self, env: &dyn heather_k1_tactics::KernelEnv, goal: &E, ctx: &[E]) -> k::Result<(Vec<u32>, Vec<u32>)> {
        let mut defs = vec![];
        let mut todo = ctx.to_vec();
        todo.push(goal.clone());
        let mut seen = HashSet::default();
        let mut out = vec![];
        for _ in 0..2048 {
            let Some(t) = todo.pop() else { break };
            if let Const(i, _) = *t {
                if !seen.insert(i) {
                    continue;
                }
                if let Some(bucket) = self.rules.get(&i) {
                    for &id in bucket.iter().rev().take(32) {
                        if !out.contains(&id) {
                            out.push(id)
                        }
                        if out.len() == 64 {
                            return Ok((out, defs));
                        }
                    }
                }
                if i as usize >= self.start
                    && let Kind::Def(body) = &env.decl(i)?.kind
                {
                    if defs.len() < 32 {
                        defs.push(i)
                    }
                    todo.push(body.clone());
                }
            } else {
                t.map(
                    &mut todo,
                    |w, x, _| {
                        w.push(x.clone());
                        Ok(x.clone())
                    },
                    |_, l| Ok(l.clone()),
                )?;
            }
        }
        Ok((out, defs))
    }
}

impl Elab<'_, '_> {
    pub(super) fn grind(&mut self, expected: Local, args: &[Node<Arg>]) -> Result<E> {
        self.module.reads.borrow_mut().record_table("GrindRule");
        self.module.reads.borrow_mut().record_table("grind");
        let goal = self.kernel_term(expected)?;
        let ctx = self.domains()?;
        let env: &dyn heather_k1_tactics::KernelEnv = self.module;
        let mut simp = Simp::in_context(env, self.a.levels.tactic_params(), &ctx);
        let mut group = None;
        let mut proofs = vec![];
        let constant = |id| Const(id, vec![L::zero(); self.module.arity(id).into()]).expr();
        for arg in args {
            let X::Path(path) = &self.ast[arg.kind.value].kind else {
                return Err(err("expected lemma or group"));
            };
            let name = path
                .iter()
                .map(|n| self.ast[n.kind])
                .collect::<Vec<_>>()
                .join("::");
            if path.len() == 1
                && let Some((i, _)) = self.local(path[0].kind)
            {
                proofs.push(var(i));
            } else if self.is_own(path) {
                return Err(self.itself(&name, self.module.lookup(&name)).at(arg.span));
            } else if let Some(id) = self.module.lookup(&name) {
                proofs.push(constant(id));
            } else if let Some(e) = self.module.ambiguity(&name) {
                return Err(e.at(arg.span));
            } else if args.len() == 1 {
                group = Some(name);
            } else {
                return Err(err(format!("unknown grind lemma `{name}`")));
            }
        }
        for row in &self.module.registrations.rules {
            let rule = row.grind_rule().unwrap();
            if group.as_deref().is_some_and(|g| g != rule.group) {
                continue;
            }
            // Not every equation can be used from left to right.
            let _ = simp.insert_proof(constant(row.decl_id));
        }
        // This can run out of steps for a goal that the rules prove.
        if let Id(t, x, y) = &*goal
            && let Ok(true) = simp.convertible(x, y)
        {
            return Ok(Refl(t.clone(), x.clone()).expr());
        }
        for (i, dom) in ctx.iter().rev().enumerate() {
            if matches!(**dom, Id(..)) {
                proofs.push(var(i))
            }
        }
        let (rules, defs) = self.module.grind.relevant(env, &goal, &ctx)?;
        proofs.extend(rules.into_iter().map(constant));
        simp.grind(&goal, &proofs, &defs)
            .map_err(|e| err(format!("grind could not close goal ({e:?})")))
    }
}
