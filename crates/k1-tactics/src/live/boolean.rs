//! Give each gate a SAT variable, interpreted by the actual Boolean term.
//! Each forbidden row is justified independently by a tiny checked table.
//! Consequently a bad encoding cannot turn a refutation into a false equality.
use super::*;

struct Clause {
    literals: Vec<usize>,
    inputs: Vec<Expr>,
}

#[derive(Default)]
struct Circuit {
    values: Vec<Expr>,
    clauses: Vec<Clause>,
}

impl<H: Host> Run<'_, H> {
    // The caller already reified both endpoints, checking arity and depth.
    fn gate(&mut self, e: &Expr, atoms: &[Expr], c: &mut Circuit) -> Result<usize> {
        self.step()?;
        if let Some(i) = c.values.iter().position(|v| v == e) {
            return Ok(i);
        }
        let i = c.values.len();
        c.values.push(e.clone());
        if atoms.contains(e) {
            return Ok(i);
        }
        let (head, inputs) = e.spine();
        let ids = inputs
            .iter()
            .map(|a| self.gate(a, atoms, c))
            .collect::<Result<Vec<_>>>()?;
        for row in 0..1usize << ids.len() {
            let a = row & 1 != 0;
            let b = row & 2 != 0;
            let out = if *head == self.sym("Bool::and")? {
                a && b
            } else if *head == self.sym("Bool::or")? {
                a || b
            } else if *head == self.sym("Bool::not")? {
                !a
            } else if *head == self.sym("xor")? {
                a != b
            } else if *head == self.sym("equal")? {
                a == b
            } else {
                *head == self.bool_ctors()?.0
            };
            let mut literals = vec![2 * i + usize::from(!out)];
            for (j, id) in ids.iter().enumerate() {
                literals.push(2 * id + ((row >> j) & 1));
            }
            c.clauses.push(Clause {
                literals,
                inputs: inputs.clone(),
            });
        }
        Ok(i)
    }

    pub(super) fn boolean_cdcl(&mut self, x: &Expr, y: &Expr, atoms: &[Expr]) -> Result<Expr> {
        let mut c = Circuit::default();
        let bad = self.sym("xor")?.apps([x.clone(), y.clone()]);
        let ty = self.sym("Bool")?;
        let (yes, no) = self.bool_ctors()?;
        let both = self.sym("Bool::and")?;
        // Push the required polarity through a top-level conjunction or
        // negated disjunction. Complementary units need no gate definitions.
        let (head, args) = x.spine();
        let mut required = vec![(bad.clone(), false)];
        if !atoms.contains(x)
            && let [a, b] = args.as_slice()
            && ((*y == no && *head == both) || (*y == yes && *head == self.sym("Bool::or")?))
        {
            required.clear();
            for term in [a, b] {
                let (op, fields) = term.spine();
                if !atoms.contains(term)
                    && let [inner] = fields.as_slice()
                    && *op == self.sym("Bool::not")?
                {
                    required.push((inner.clone(), *y == no));
                } else {
                    required.push((term.clone(), *y == yes));
                }
            }
        }
        let inputs: Vec<_> = required.iter().map(|(e, _)| e.clone()).collect();
        let complementary =
            required.len() == 2 && inputs[0] == inputs[1] && required[0].1 != required[1].1;
        let mut units = vec![];
        for (term, negative) in required {
            let id = self.gate(&term, if complementary { &inputs } else { atoms }, &mut c)?;
            units.push(2 * id + usize::from(negative));
        }
        let split = c.clauses.len();
        for l in units {
            c.clauses.push(Clause {
                literals: vec![l],
                inputs: vec![],
            });
        }
        let v = self
            .sym("bool_env")?
            .app(self.list(ty.clone(), c.values.clone())?);
        let mut cs = Vec::new();
        for clause in &c.clauses {
            let ns = clause
                .literals
                .iter()
                .map(|&n| NatLit(n as u64).expr())
                .collect();
            cs.push(self.list(Nat.expr(), ns)?);
        }
        let db = self.list(self.sym("List")?.app(Nat.expr()), cs)?;
        let rejected = self.cdcl(&[
            db.clone(),
            NatLit(c.values.len() as u64).expr(),
            NatLit(self.left as u64).expr(),
            v.clone(),
        ])?;
        // Expand just the Boolean connectives of all_true. The kernel
        // converts literal lookup and the fold against the original list.
        let mut tail = yes.clone();
        let mut proof = refl(ty.clone(), tail.clone());

        for (i, clause) in c.clauses.iter().enumerate().rev() {
            let mut row = no.clone();
            for &l in clause.literals.iter().rev() {
                let sign = if l % 2 == 0 { &no } else { &yes };
                let lit = self
                    .sym("xor")?
                    .apps([c.values[l / 2].clone(), sign.clone()]);
                row = self.sym("Bool::or")?.apps([lit, row]);
            }
            let next = both.apps([row.clone(), tail.clone()]);
            if i == split {
                proof = self.boolean(&Id(ty.clone(), next.clone(), bad.clone()).expr(), &inputs)?;
            } else if i < split {
                let p = self.boolean(
                    &Id(ty.clone(), row.clone(), yes.clone()).expr(),
                    &clause.inputs,
                )?;
                proof = self.sym("cong_binary")?.apps([
                    both.clone(),
                    row,
                    tail,
                    yes.clone(),
                    bad.clone(),
                    p,
                    proof,
                ]);
            }
            tail = next;
        }
        let all = self.sym("all_true")?.apps([db, v]);
        let back = self
            .sym("sym")?
            .apps([ty.clone(), all.clone(), bad.clone(), proof]);
        let eq = self.sym("trans")?.apps([ty, bad, all, no, back, rejected]);
        Ok(self.sym("xor_no")?.apps([x.clone(), y.clone(), eq]))
    }
}
