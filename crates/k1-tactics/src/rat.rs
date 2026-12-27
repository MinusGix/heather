//! Cross multiplication for full/num's unreduced `Rat::mk`.
use super::*;

/// Module IDs for Rat::Same (Rat::mk numerator denominator_index) (...).
/// Negative products reduce to Int::neg_of_nat ((k+1) * den).
#[derive(Clone, Copy, Debug)]
pub struct RatIds {
    pub same: u32,
    pub mk_rat: u32,
    pub int: u32,
    pub of_nat: u32,
    pub neg_succ: u32,
    pub neg_of_nat: u32,
}

fn args<const N: usize>(e: &Expr, id: u32) -> Result<[Expr; N]> {
    let (head, fields) = e.spine();
    if !matches!(&**head,Const(i,ls) if *i==id && ls.is_empty()) {
        return Err(Error::Expected("fraction constructor"));
    }
    fields.try_into().map_err(|_| Error::Mismatch)
}

impl Simp<'_> {
    /// Compare like-signed fractions, including polynomial numerators and
    /// denominator indices. K1 must convert the lifted path to the exact
    /// original Rat::Same target, including both denominator successors.
    pub fn rat_ring(&self, goal: &Expr, ids: RatIds, laws: &NatLemmas) -> Result<Expr> {
        let [x, y] = args(goal, ids.same)?;
        let [a, b] = args(&x, ids.mk_rat)?;
        let [c, d] = args(&y, ids.mk_rat)?;
        let (left, right, wrap) =
            if let (Ok([a]), Ok([c])) = (args(&a, ids.of_nat), args(&c, ids.of_nat)) {
                (a, c, ids.of_nat)
            } else {
                let [a] = args(&a, ids.neg_succ)?;
                let [c] = args(&c, ids.neg_succ)?;
                (Succ(a).expr(), Succ(c).expr(), ids.neg_of_nat)
            };
        let mul = Const(laws.mul, vec![]).expr();
        let lhs = mul.apps([left, Succ(d).expr()]);
        let rhs = mul.apps([right, Succ(b).expr()]);
        let path = self.nat_ring_candidate(&Id(Nat.expr(), lhs.clone(), rhs.clone()).expr(), laws)?;
        let [int, wrap] = [ids.int, wrap].map(|id| Const(id, vec![]).expr());
        let proof = cong(
            Nat.expr(),
            int,
            wrap,
            lhs,
            rhs,
            path,
        )?;
        self.check(goal.clone(), proof.clone())?;
        Ok(proof)
    }
}

impl Simp<'_> {
    /// Normalize symbolic fractions using the same polynomial algorithm as
    /// ordinary rings but with Rat::Same congruence in place of path induction.
    pub fn rat_algebra(
        &self,
        goal: &Expr,
        products: bool,
        lookup: impl Fn(&str) -> Option<u32>,
    ) -> Result<Expr> {
        let (laws, rel) = Self::rat_laws(lookup)?;
        let product = if products { laws.product.as_ref() } else { None };
        self.algebra_with_relation(goal, &laws, product, Some(&rel))
    }

    pub(super) fn rat_laws(
        lookup: impl Fn(&str) -> Option<u32>,
    ) -> Result<(AlgebraLemmas, abel::RelationLemmas)> {
        let get = |name| lookup(name).map(|id| Const(id, vec![]).expr())
            .ok_or(Error::Expected("Rat law"));
        let rel = abel::RelationLemmas {
            ty: get("Rat")?,
            relation: get("Rat::Same")?,
            refl: get("same_refl")?,
            sym: get("same_sym")?,
            trans: get("same_trans")?,
            add: get("radd_respects")?,
            neg: Some(get("rneg_respects")?),
            mul: Some(get("rmul_respects")?),
        };
        // rsub is definitionally addition of a negation.
        let sub = get("rsub")?;
        let unfold = rel.refl.app(sub.apps([Var(1).expr(), Var(0).expr()]));
        let laws = AlgebraLemmas {
            add: get("radd")?,
            zero: get("rzero")?,
            add_assoc: get("radd_assoc")?,
            add_comm: get("radd_comm")?,
            add_zero: get("radd_zero")?,
            group: Some(GroupLemmas {
                neg: get("rneg")?,
                sub,
                add_neg: get("radd_neg")?,
                sub_eq_add_neg: Lam(rel.ty.clone(), Lam(rel.ty.clone(), unfold).expr()).expr(),
                neg_add: get("rneg_add")?,
                neg_neg: get("rneg_neg")?,
            }),
            product: Some(ProductLemmas {
                mul: get("rmul")?,
                one: get("rone")?,
                mul_assoc: get("rmul_assoc")?,
                mul_comm: get("rmul_comm")?,
                mul_one: get("rmul_one")?,
                mul_zero: get("rmul_zero")?,
                left_distrib: get("rmul_add_distr")?,
                mul_neg: Some(get("minus_product")?),
            }),
        };
        Ok((laws, rel))
    }
}
