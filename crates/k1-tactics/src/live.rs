//! Invocation-local drivers for the K1 tactic corpus. All globals are
//! resolved against the current prefix. No arena IDs survive a call.
mod cache;
mod boolean;
mod solvers;
mod protocol;
/// Extended dependent request signature. Load after reflect_kit.
pub const REQUESTS_V2: &str = include_str!("live/requests.hthr");
pub use cache::*;
/// Optional checked CutSat bridge from a constant equality clash to disequality.
pub const CUTSAT_CONSTANT_EQ: &str = include_str!("live/constant_eq.hthr");
use crate::{KernelEnv, NatLemmas, Simp, refl};
use k1::{Expr, LevelExpr, Node::*};

type Result<T> = std::result::Result<T, String>;

/// The host owns all mutable state and checks quotations in the original scope.
pub trait Host {
    type Mark;
    /// Optional module adapter. Decode arithmetic cuts against the current
    /// prefix and return e.g. heather_k1_omega::cutsat. The runner specializes
    /// the closed proof and checks it against the live goal before quotation.
    fn cutsat_certificate(&self, _goal: &Expr, _args: &[Expr], _fuel: u64)
        -> Option<k1::Result<k1::Decl>> {
        None
    }
    fn global(&self, name: &str) -> Option<u32>;
    fn context(&self) -> (&dyn KernelEnv, u16, &[Expr]);
    fn reduce(&mut self, term: &Expr, fuel: u64) -> k1::Result<Expr>;
    fn mark(&self) -> Self::Mark;
    fn restore(&mut self, mark: Self::Mark);
    fn assign(&mut self, slot: u32, term: Expr) -> bool;
    fn get(&self, slot: u32) -> Option<&Expr>;
    fn quote(&mut self, term: Expr) -> k1::Result<Expr>;
}

#[derive(Clone, Copy)]
pub enum Procedure {
    /// Reify using the supplied atoms. Above four distinct inputs, load
    /// cdcl_bool alongside bool_taut for non-convertible endpoints.
    BoolTaut,
    /// Given clauses, steps and valuation, apply the imported refutation theorem.
    Lrat,
    /// Search clauses with variable count and fuel. Supply a valuation for refutation.
    Cdcl,
    /// Check a certificate or evaluate a wraparound diagnosis.
    CutSat,
    /// Use the checked add/mul laws from ring.hthr.
    Ring,
    /// Run a closed Tac<Bool> program. MatchConclusion(i, 0) tests the
    /// i-th argument against the live goal, replying with empty slots for
    /// an exact proof and None for a mismatch. Pure(True) submits the last
    /// successful candidate. Also accepts protocol requests.
    Search(&'static str),
    /// Run a closed Tac<Expr> or Tac<Bool> program with scoped requests.
    Program(&'static str),
    /// Apply a named lemma to the checked arguments.
    Apply(&'static str),
}

/// Steps meter reification, continuations and reductions. Each reduction
/// has a separate kernel fuel ceiling. Host requests have an independent cap.
pub struct TacRunner {
    pub name: &'static str,
    pub procedure: Procedure,
    pub steps: usize,
    pub fuel: u64,
}

struct Run<'a, H> {
    host: &'a mut H,
    left: usize,
    fuel: u64,
}

const TABLE_ATOMS: usize = 4;

fn kernel(e: k1::Error) -> String {
    format!("live tactic: {e:?}")
}

impl TacRunner {
    pub fn run(&self, host: &mut impl Host, goal: &Expr, args: &[Expr]) -> Result<Expr> {
        let mut r = Run {
            host,
            left: self.steps,
            fuel: self.fuel,
        };
        r.step()?;
        let proof = match self.procedure {
            Procedure::BoolTaut => r.boolean(goal, args)?,
            Procedure::Lrat => {
                let [cs, steps, v] = args else {
                    return Err("expected clauses, steps, valuation".into());
                };
                r.refute("refuted", cs, steps, v)?
            }
            Procedure::Cdcl => r.cdcl(args)?,
            Procedure::CutSat => r.cutsat(goal, args)?,
            Procedure::Ring if args.is_empty() => r.ring(goal)?,
            Procedure::Ring => return Err("ring takes no arguments".into()),
            Procedure::Search(program) => r.program(program, goal, args, true)?,
            Procedure::Program(program) => r.program(program, goal, args, false)?,
            Procedure::Apply(name) => r.sym(name)?.apps(args.iter().cloned()),
        };
        r.host.quote(proof).map_err(kernel)
    }
}

impl<H: Host> Run<'_, H> {
    fn step(&mut self) -> Result<()> {
        self.left = self.left.checked_sub(1).ok_or("tactic steps exhausted")?;
        Ok(())
    }

    fn whnf(&mut self, e: &Expr) -> Result<Expr> {
        self.step()?;
        self.host.reduce(e, self.fuel).map_err(kernel)
    }

    fn id(&self, name: &str) -> Result<u32> {
        self.host
            .global(name)
            .ok_or_else(|| format!("missing tactic global {name}"))
    }

    fn sym(&self, name: &str) -> Result<Expr> {
        let id = self.id(name)?;
        let n = self.host.context().0.decl(id).map_err(kernel)?.univ_params;
        Ok(Const(id, vec![LevelExpr::zero(); n.into()]).expr())
    }

    fn bool_ctors(&self) -> Result<(Expr, Expr)> {
        if self.host.global("true").is_some() && self.host.global("false").is_some() {
            Ok((self.sym("true")?, self.sym("false")?))
        } else {
            Ok((self.sym("True")?, self.sym("False")?))
        }
    }

    fn decide(&mut self, check: Expr) -> Result<Expr> {
        let yes = self.bool_ctors()?.0;
        if self.whnf(&check)? != yes {
            return Err("decision procedure returned false".into());
        }
        // K1 must independently convert the actual check to True.
        Ok(refl(self.sym("Bool")?, yes))
    }

    fn reify(&mut self, e: &Expr, atoms: &[Expr], used: &mut Vec<Expr>, depth: usize) -> Result<Expr> {
        self.step()?;
        let depth = depth.checked_sub(1).ok_or("formula too deep")?;
        if atoms.contains(e) {
            let i = used.iter().position(|a| a == e).unwrap_or_else(|| {
                used.push(e.clone());
                used.len() - 1
            });
            return Ok(self.sym("BAtom")?.app(NatLit(i as u64).expr()));
        }
        let (head, args) = e.spine();
        if let Const(id, _) = **head {
            for (op, ctor, n) in [
                ("Bool::and", "BAnd", 2),
                ("Bool::or", "BOr", 2),
                ("xor", "BXor", 2),
                ("Bool::not", "BNot", 1),
                ("equal", "BSame", 2),
            ] {
                if args.len() == n && self.host.global(op) == Some(id) {
                    let mut t = self.sym(ctor)?;
                    for arg in &args {
                        t = t.app(self.reify(arg, atoms, used, depth)?);
                    }
                    return Ok(t);
                }
            }
            let (yes, no) = self.bool_ctors()?;
            if *e == yes || *e == no {
                return Ok(self.sym("BLit")?.app(e.clone()));
            }
        }
        Err("unlisted boolean atom".into())
    }

    fn boolean(&mut self, goal: &Expr, atoms: &[Expr]) -> Result<Expr> {
        let Id(_, x, y) = &**goal else {
            return Err("expected equality".into());
        };
        // Keep the original small-table order. Larger requests can list
        // duplicates and unused inputs, which need no valuation slots.
        let mut used = if atoms.len() <= TABLE_ATOMS { atoms.to_vec() } else { Vec::new() };
        let l = self.reify(x, atoms, &mut used, 64)?;
        let r = self.reify(y, atoms, &mut used, 64)?;
        if used.len() > TABLE_ATOMS {
            // Still validate the complete formula and the atom list above.
            // Quotation independently checks this conversion at the live goal.
            let (env, levels, ctx) = self.host.context();
            if Simp::in_context(env, levels, ctx).convertible(x, y).map_err(kernel)? {
                return Ok(refl(self.sym("Bool")?, x.clone()));
            }
            self.id("cd_search")?;
            return self.boolean_cdcl(x, y, &used);
        }
        let rows = 1usize << used.len();
        self.left = self.left.checked_sub(rows).ok_or("tactic steps exhausted")?;
        let ty = self.sym("Bool")?;
        let n = NatLit(used.len() as u64).expr();
        let xs = self.list(ty, used)?;
        let env = self.sym("bool_env")?.app(xs.clone());
        let ok =
            self.decide(
                self.sym("bool_check")?
                    .apps([n.clone(), env, l.clone(), r.clone()]),
            )?;
        Ok(self.sym("sound")?.apps([xs, n, l, r, ok]))
    }

    fn ring(&mut self, goal: &Expr) -> Result<Expr> {
        let laws = NatLemmas {
            add: self.id("add")?,
            mul: self.id("mul")?,
            add_zero: self.sym("az")?,
            zero_add: self.sym("za")?,
            add_succ: self.sym("next")?,
            add_assoc: self.sym("aa")?,
            add_comm: self.sym("ac")?,
            mul_zero: self.sym("mz")?,
            mul_succ: self.sym("ms")?,
            mul_assoc: self.sym("ma")?,
            mul_comm: self.sym("mc")?,
            left_distrib: self.sym("dist")?,
        };
        if let Const(id, _) = **goal.spine().0
            && self.host.global("Rat::Same") == Some(id)
        {
            let ids = crate::RatIds {
                same: id,
                mk_rat: self.id("Rat::mk")?,
                int: self.id("Int")?,
                of_nat: self.id("OfNat")?,
                neg_succ: self.id("NegSucc")?,
                neg_of_nat: self.id("Int::neg_of_nat")?,
            };
            let (env, levels, ctx) = self.host.context();
            return Simp::in_context(env, levels, ctx).rat_ring(goal, ids, &laws).map_err(kernel);
        }
        let goal = self.whnf(goal)?;
        let (env, levels, ctx) = self.host.context();
        Simp::in_context(env, levels, ctx)
            .nat_ring_candidate(&goal, &laws)
            .map_err(kernel)
    }

    fn candidate(&mut self, fields: &[Expr], args: &[Expr], found: &mut Option<Expr>) -> Result<Expr> {
        let [index, target] = fields else {
            return Err("unsupported request".into());
        };
        if !matches!(*self.whnf(target)?, Zero | NatLit(0)) {
            return Err("expected MatchConclusion for goal 0".into());
        }
        let i = match *self.whnf(index)? {
            Zero => 0,
            NatLit(i) => usize::try_from(i).map_err(|_| "candidate overflow")?,
            _ => return Err("expected candidate index".into()),
        };
        let p = args.get(i).ok_or("unknown candidate")?.clone();
        let mark = self.host.mark();
        let checked = if self.host.assign(0, p) {
            self.host
                .get(0)
                .cloned()
                .ok_or(k1::Error::Expected("candidate hole"))
                .and_then(|term| self.host.quote(term))
        } else {
            self.host.restore(mark);
            return Err("candidate hole occupied".into());
        };
        self.host.restore(mark);
        let slots = self.sym("TypedSlots")?;
        let reply = match checked {
            Ok(p) => {
                *found = Some(p);
                let empty = self
                    .sym("Nil")?
                    .app(self.sym("Option")?.app(self.sym("Expr")?));
                self.sym("Some")?
                    .apps([slots, self.sym("TypedSlots::mk")?.app(empty)])
            }
            Err(k1::Error::Mismatch) => self.sym("None")?.app(slots),
            Err(e) => return Err(kernel(e)),
        };
        Ok(reply)
    }
}
