//! Head reduction for conversion only. Keep the original terms for K1.
use super::*;

impl Arena {
    #[inline]
    pub(super) fn whnf(&mut self, module: &Module, x: E, d: usize) -> Result<E> {
        let original = self.zonk(x)?;
        match self.get(original) {
            App(..) | Global(_) | Elim(..) => self.reduce_head(module, original, d),
            _ => Ok(original),
        }
    }

    fn reduce_head(&mut self, module: &Module, original: E, d: usize) -> Result<E> {
        let mut head = original;
        let mut args = Vec::new();
        let mut changed = false;
        loop {
            self.tick(d)?;
            match self.get(head) {
                App(f, x) => {
                    args.push(x);
                    head = f;
                    continue;
                }
                Global(id) => {
                    let Some(&Some(body)) = module.definitions.get(id as usize) else { break };
                    head = self.import(module, body, d)?;
                }
                Lam(_, body) if !args.is_empty() => {
                    head = self.sub(body, args.pop().unwrap())?;
                }
                Rec(id) => {
                    let Some(value) = self.iota(module, id, &mut args, d)? else { break };
                    head = value;
                }
                Elim(m, base, step, x) => {
                    let x = self.whnf(module, x, d + 1)?;
                    head = match self.get(x) {
                        Zero | Lit(0) => base,
                        Succ(_) | Lit(_) => {
                            let pred = match self.get(x) {
                                Succ(p) => p,
                                Lit(n) => self.put(Lit(n - 1))?,
                                _ => unreachable!(),
                            };
                            let ih = self.put(Elim(m, base, step, pred))?;
                            self.apply(step, &[pred, ih])?
                        }
                        _ => break,
                    };
                }
                _ => break,
            }
            changed = true;
        }
        if !changed {
            return Ok(original);
        }
        args.reverse();
        self.apply(head, &args)
    }
}

#[test]
fn conversion_spends_declaration_fuel() {
    let mut a = Arena::default();
    a.reset();
    let n = a.put(Nat).unwrap();
    let x = a.put(Var(0)).unwrap();
    let f = a.put(Lam(n, x)).unwrap();
    let redex = a.put(App(f, n)).unwrap();
    let m = Module::default();
    a.levels.fuel = 1;
    assert_eq!(a.whnf(&m, redex, 0), Err("fuel"));
    a.levels.fuel = 10;
    assert_eq!(a.whnf(&m, redex, 0), Ok(n));
    assert_eq!(a.get(redex), App(f, n));
}
