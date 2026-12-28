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
