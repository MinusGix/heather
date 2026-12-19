use crate::{Error, Fuel, Result};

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
        self.subst_metered(args, &mut Fuel::new(u64::MAX))
    }
    pub(crate) fn subst_metered(&self, args: &[Self], fuel: &mut Fuel) -> Result<Self> {
        // Sparse two-byte radix table. Each touched page costs at most
        // 256 slots, even for widely separated destination parameters.
        let mut pages: Vec<Vec<Option<u64>>> = Vec::new();
        let mut out = Self::constant(self.constant);
        fuel.charge(self.params.len())?;
        for &(p, k) in &self.params {
            let arg = args.get(p as usize).ok_or(Error::Level)?;
            fuel.charge(arg.params.len())?;
            out.constant = out
                .constant
                .max(arg.constant.checked_add(k).ok_or(Error::Overflow)?);
            for &(q, j) in &arg.params {
                let [hi, lo] = q.to_be_bytes();
                let i = hi as usize;
                if pages.len() <= i {
                    pages.resize_with(i + 1, Vec::new)
                }
                let page = &mut pages[i];
                let n = lo as usize;
                if page.len() <= n {
                    page.resize(n + 1, None)
                }
                // j <= arg.constant, whose addition was checked above.
                page[n] = Some(page[n].unwrap_or(0).max(j + k));
            }
        }
        for (hi, page) in pages.into_iter().enumerate() {
            for (lo, offset) in page.into_iter().enumerate() {
                if let Some(k) = offset {
                    fuel.tick()?;
                    out.params
                        .push((u16::from_be_bytes([hi as u8, lo as u8]), k));
                }
            }
        }
        Ok(out)
    }
}
