use super::{Decl, Module, support};
use heather_k1::Env;

// K1 discards theorem bodies after checking. Recheck the original declaration
// stream with bodies retained so the dependency audit can inspect every proof.
pub fn transparent(decls: Vec<Decl>, m: &Module) -> Env {
    let mut env = Env::default();
    for mut d in decls {
        if let Decl::Def {
            reducible, body, ..
        } = &mut d
        {
            // Normalize only the closed cursor bound, never a parser or
            // its result. Its omega proof contains unreachable ElimEmpty arms.
            if Some(env.len() as u32) == m.lookup("room") {
                *body = env.whnf(0, body, support::FUEL).unwrap();
            }
            *reducible = true;
        }
        env.add(&d, support::FUEL)
            .unwrap_or_else(|e| panic!("{}: {e:?}", env.len()));
    }
    env
}
