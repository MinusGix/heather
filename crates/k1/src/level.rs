use crate::{Error, Result};

/// max(floor, p_i + k_i). The floor is the value at the all-zero valuation.
#[derive(Clone, Default, Debug, Hash, PartialEq, Eq)]
pub struct LevelExpr {
    pub(crate) constant: u64,
    pub(crate) params: Vec<(u16, u64)>,
}

impl LevelExpr {
    pub fn zero() -> Self {
        Self::default()
    }
    pub fn constant(n: u64) -> Self {
        Self {
            constant: n,
            params: vec![],
        }
    }
    pub fn param(p: u16) -> Self {
        Self {
            constant: 0,
            params: vec![(p, 0)],
        }
    }
    pub fn floor(&self) -> u64 {
        self.constant
    }
    pub fn offsets(&self) -> &[(u16, u64)] {
        &self.params
    }
    pub fn const_only(&self) -> bool {
        self.params.is_empty()
    }
    pub(crate) fn validate(&self, n: u16) -> Result<()> {
        if self
            .params
            .iter()
            .any(|&(p, k)| p >= n || k > self.constant)
            || self.params.windows(2).any(|w| w[0].0 >= w[1].0)
        {
            Err(Error::Level)
        } else {
            Ok(())
        }
    }
    pub fn succ(&self) -> Result<Self> {
        self.add(1)
    }
    pub fn add(&self, k: u64) -> Result<Self> {
        let constant = self.constant.checked_add(k).ok_or(Error::Overflow)?;
        Ok(Self {
            constant,
            params: self.params.iter().map(|&(p, j)| (p, j + k)).collect(),
        })
    }
    pub fn max(&self, b: &Self) -> Self {
        let mut out = Self::constant(self.constant.max(b.constant));
        let mut right = b.params.iter().copied().peekable();
        for &(p, k) in &self.params {
            while let Some(t) = right.next_if(|t| t.0 < p) {
                out.params.push(t)
            }
            let j = right.next_if(|t| t.0 == p).map_or(k, |(_, j)| k.max(j));
            out.params.push((p, j));
        }
        out.params.extend(right);
        out
    }
    pub fn is_leq(&self, b: &Self) -> bool {
        let mut right = b.params.iter().copied().peekable();
        self.constant <= b.constant
            && self.params.iter().all(|&(p, k)| {
                while right.next_if(|t| t.0 < p).is_some() {}
                right.next_if(|&(q, j)| q == p && k <= j).is_some()
            })
    }
    pub fn subst(&self, args: &[Self]) -> Result<Self> {
        self.params
            .iter()
            .try_fold(Self::constant(self.constant), |acc, &(p, k)| {
                Ok(acc.max(&args.get(p as usize).ok_or(Error::Level)?.add(k)?))
            })
    }
}
