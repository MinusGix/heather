//! Cross multiplication for full/num's unreduced MkRat constructor.
use super::*;

/// Module IDs for rSame (MkRat numerator denominator_index) (...).
/// Negative products reduce to negOfNat ((k+1) * den).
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
    /// original rSame target, including both denominator successors.
    ///
    /// The target computes to an equality of products. They may use the `mul`
    /// of `laws`, or a recursive multiplication that `mul` doesn't compute to.
    /// `computing` is then that one, and a proof that it equals `mul` as a
    /// function.
    pub fn rat_ring(&self, goal: &Expr, ids: RatIds, laws: &NatLemmas, computing: Option<(u32, &Expr)>) -> Result<Expr> {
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
        let sides = [[left, Succ(d).expr()], [right, Succ(b).expr()]];
        let products = |mul: &Expr, by: usize| -> Result<[Expr; 2]> {
            let [[a, b], [c, d]] = &sides;
            let product = |x: &Expr, y: &Expr| Ok(mul.apps([lift(x, by)?, lift(y, by)?]));
            Ok([product(a, b)?, product(c, d)?])
        };
        let cross = |[lhs, rhs]: [Expr; 2]| Id(Nat.expr(), lhs, rhs).expr();
        let mul = Const(laws.mul, vec![]).expr();
        let mut path = self.nat_ring_candidate(&cross(products(&mul, 0)?), laws)?;
        let mut sides = products(&mul, 0)?;
        let [int, wrap] = [ids.int, wrap].map(|id| Const(id, vec![]).expr());
        let direct = Id(int.clone(), wrap.app(sides[0].clone()), wrap.app(sides[1].clone())).expr();
        if let Some((raw, same)) = computing && !self.convertible(goal, &direct)? {
            // Carry `lhs = rhs` from `mul` back to `raw`.
            let raw = Const(raw, vec![]).expr();
            let binary = Pi(Nat.expr(), Pi(Nat.expr(), Nat.expr()).expr()).expr();
            sides = products(&raw, 0)?;
            let back = Pi(cross(products(&Var(1).expr(), 2)?), cross(products(&raw, 3)?)).expr();
            let motive = Lam(binary.clone(), Lam(Id(binary, raw.clone(), Var(0).expr()).expr(), back).expr()).expr();
            let stay = Lam(cross(sides.clone()), Var(0).expr()).expr();
            path = J(motive, stay, same.clone()).expr().app(path);
        }
        let [lhs, rhs] = sides;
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
    /// ordinary rings but with rSame congruence in place of path induction.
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
            relation: get("rSame")?,
            refl: get("same_refl")?,
            sym: get("same_sym")?,
            trans: get("same_trans")?,
            add: get("radd_respects")?,
            neg: get("rneg_respects")?,
            mul: get("rmul_respects")?,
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
