//! Resolve one dictionary for a carrier and take every operation and law
//! from that same piece of evidence. No theorem names are synthesized.
use super::*;
use crate::solve::Node as S;
use heather_k1_tactics::{AlgebraLemmas, GroupLemmas, ProductLemmas};

const RINGS: &[&str] = &["OrderedCommRing", "CommRing", "Ring", "CommSemiring"];
const ADDITIVE: &[&str] = &[
    "OrderedCommRing",
    "CommRing",
    "Ring",
    "OrderedAddCommGroup",
    "AddCommGroup",
    "AddGroup",
    "CommSemiring",
    "Semiring",
    "AddCommMonoid",
];

#[derive(Clone, Copy)]
pub(super) struct Dictionary {
    value: Local,
    ty: Local,
}

impl Elab<'_, '_> {
    pub(crate) fn has_algebra(&self) -> bool {
        self.module.known("Algebra::AddSemigroup").is_some()
            || self.module.known("AddSemigroup").is_some()
    }

    // Also accept explicit dictionary parameters, which ordinary instance
    // search intentionally ignores. Match the carrier before taking fields.
    pub(super) fn algebra_dictionary(
        &mut self,
        carrier: Local,
        classes: &[&str],
    ) -> Result<Option<Dictionary>> {
        let carrier = self.a.zonk(carrier)?;
        if !self.a.is_ground(carrier) {
            return Ok(None);
        }
        let ids: Vec<_> = classes
            .iter()
            .filter_map(|name| {
                self.module
                    .known(&format!("Algebra::{name}"))
                    .or_else(|| self.module.known(name))
            })
            .filter(|id| {
                self.module
                    .families
                    .get(id)
                    .is_some_and(|f| f.eta && f.params.len() == 1)
            })
            .collect();
        if ids.is_empty() {
            return Ok(None);
        }
        for (i, &(_, ty)) in self.ctx.iter().rev().enumerate() {
            let (S::Global(id, _), args) = self.a.head_args(ty) else {
                continue;
            };
            if !ids.contains(&id) {
                continue;
            }
            let [a] = args.as_slice() else { continue };
            let a = self.a.shift(*a, i as u32 + 1)?;
            match self.a.attempt(self.module, a, carrier, false) {
                Ok(()) => {
                    return Ok(Some(Dictionary {
                        value: self.a.put(S::Var(i as u32))?,
                        ty: self.a.shift(ty, i as u32 + 1)?,
                    }));
                }
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => {}
            }
        }
        // Consult the existing instance trie, including parent projections
        // and polymorphic prerequisites. Each failed search is speculative.
        for id in ids {
            let mark = self.a.mark();
            let levels = match self.module.arity(id) {
                0 => vec![],
                1 => vec![self.carrier_level(carrier, 0)?],
                _ => continue,
            };
            let ls = self.a.levels.list(levels)?;
            let head = self.a.put(S::Global(id, ls))?;
            let ty = self.a.put(S::App(head, carrier))?;
            match self.algebra_instance(ty) {
                Ok(value) => return Ok(Some(Dictionary { value, ty })),
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => self.a.rollback(mark),
            }
        }
        Ok(None)
    }

    fn algebra_projection(
        &mut self,
        dict: Dictionary,
        field: &str,
    ) -> Result<Option<(Local, Local)>> {
        let has_field = |f: &crate::nominal::Family| f.projections.iter().any(|s| s == field);
        let S::Global(id, _) = self.a.head_args(dict.ty).0 else {
            return Ok(None);
        };
        let (value, ty) = if self.module.families.get(&id).is_some_and(has_field) {
            (dict.value, dict.ty)
        } else if let Some(pair) = self
            .a
            .inherited(self.module, dict.value, dict.ty, |_, f| has_field(f))?
        {
            pair
        } else {
            return Ok(None);
        };
        self.project(value, ty, field).map(Some)
    }

    pub(crate) fn algebra_op(
        &mut self,
        carrier: Local,
        field: &str,
    ) -> Result<Option<(Local, Local)>> {
        let classes: &[&str] = match field {
            "le" | "lt" => &["OrderedCommRing", "OrderedAddCommGroup"],
            "mul" | "one" => &[
                "OrderedCommRing",
                "CommRing",
                "Ring",
                "CommSemiring",
                "Semiring",
            ],
            "neg" | "sub" => &[
                "OrderedCommRing",
                "CommRing",
                "Ring",
                "OrderedAddCommGroup",
                "AddCommGroup",
                "AddGroup",
            ],
            _ => ADDITIVE,
        };
        let mut dict = self.algebra_dictionary(carrier, classes)?;
        if dict.is_none() && matches!(field, "add" | "zero") {
            dict = self.algebra_dictionary(carrier, &["AddMonoid", "AddSemigroup"])?;
        }
        let Some(dict) = dict else { return Ok(None) };
        self.algebra_projection(dict, field)
    }

    pub(super) fn algebra_law(&mut self, dict: Dictionary, field: &str) -> Result<E> {
        let (proof, _) = self
            .algebra_projection(dict, field)?
            .ok_or_else(|| err(format!("missing algebra law {field}")))?;
        self.kernel_term(proof)
    }

    pub(super) fn algebra_laws(&mut self, dict: Dictionary, ring: bool) -> Result<AlgebraLemmas> {
        let group = if let Some((neg, _)) = self.algebra_projection(dict, "neg")? {
            Some(GroupLemmas {
                neg: self.kernel_term(neg)?,
                sub: self.algebra_law(dict, "sub")?,
                add_neg: self.algebra_law(dict, "add_neg")?,
                sub_eq_add_neg: self.algebra_law(dict, "sub_eq_add_neg")?,
                neg_add: self.algebra_law(dict, "neg_add")?,
                neg_neg: self.algebra_law(dict, "neg_neg")?,
            })
        } else {
            None
        };
        let product = if ring {
            Some(ProductLemmas {
                mul: self.algebra_law(dict, "mul")?,
                one: self.algebra_law(dict, "one")?,
                mul_assoc: self.algebra_law(dict, "mul_assoc")?,
                mul_comm: self.algebra_law(dict, "mul_comm")?,
                mul_one: self.algebra_law(dict, "mul_one")?,
                mul_zero: self.algebra_law(dict, "mul_zero")?,
                left_distrib: self.algebra_law(dict, "left_distrib")?,
                mul_neg: group
                    .as_ref()
                    .map(|_| self.algebra_law(dict, "mul_neg"))
                    .transpose()?,
            })
        } else {
            None
        };
        Ok(AlgebraLemmas {
            add: self.algebra_law(dict, "add")?,
            zero: self.algebra_law(dict, "zero")?,
            add_assoc: self.algebra_law(dict, "add_assoc")?,
            add_comm: self.algebra_law(dict, "add_comm")?,
            add_zero: self.algebra_law(dict, "add_zero")?,
            group,
            product,
        })
    }

    pub(super) fn generic_algebra(&mut self, name: &str, expected: Local) -> Result<Option<E>> {
        let expected = self.a.zonk(expected)?;
        let S::Id(carrier, ..) = self.a.get(expected) else {
            return Ok(None);
        };
        if !self.has_algebra() || matches!(self.a.get(carrier), S::Nat) {
            return Ok(None);
        }
        let ring = name == "ring";
        let classes = if ring { RINGS } else { ADDITIVE };
        let Some(dict) = self.algebra_dictionary(carrier, classes)? else {
            return Ok(None);
        };
        let goal = self.kernel_term(expected)?;
        let laws = self.algebra_laws(dict, ring)?;
        let ctx = self.domains()?;
        let simp = Simp::in_context(&self.state().env, self.a.levels.tactic_params(), &ctx);
        let proof = if ring {
            simp.with_names(&goal, |s, g| s.ring(g, &laws))
        } else {
            simp.with_names(&goal, |s, g| s.abel(g, &laws))
        };
        match proof {
            Ok(term) => Ok(Some(term)),
            Err(k::Error::Mismatch) => Err(err(format!("{name} failed: normal forms differ"))),
            Err(e) => Err(e.into()),
        }
    }
}
