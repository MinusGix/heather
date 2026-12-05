//! Untrusted bridge from Heather's elaborated `Ψ` to `K0` (`heather-core-kernel`),
//! sweeping real library modules (`lib/std/data/list.hthr` and `lib/kernel_model/`)
//! through the `.k0` wire format and verifying them in `K0`.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use heather_cli::loader;
use heather_core_kernel::check::{CheckConfig, DeclStatus, check_env};
use heather_core_kernel::expr::{
    Decl, Expr, Level as KLevel, Node, app, fst, konst, lam, mk_fin, mk_vec, pair, pi, rc, sigma,
    snd, sort, var,
};
use heather_core_kernel::wire::{decode, encode, prune};
use heather_elab::Elaborator;
use heather_kernel::layer::Layer;
use heather_kernel::level::Level;
use heather_kernel::rc::Rc as KRc;
use heather_kernel::term::{
    CtxBase, GlobalBinding, GlobalCtx, GlobalVar, LocalSubst, SubstTail, Term, Type,
    vec_items_chain, vec_items_live, vec_lit_chain, vec_lit_in_range,
};
use heather_kernel::typing::{
    DEFAULT_FUEL, spell_checked_for_export, spell_checked_for_export_ty,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn elab_for_export(modules: &[loader::Module]) -> Elaborator {
    let root = repo_root();
    let decl_cache = heather_cache::shared_store(&root, heather_cache::DECL_CACHE);
    let (cache, _) = heather_cache::Cache::open(decl_cache);
    let cache = Arc::new(cache);
    let mut e = Elaborator::with_prelude_for_export().expect("prelude");
    e.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);
    for m in modules {
        e.elab_module_source(&m.name, &m.src)
            .unwrap_or_else(|err| panic!("{}: {err}", m.name));
    }
    e.set_gate(Arc::new(heather_elab::gate::NoGate));
    e
}

struct Bridge<'a> {
    at: usize,
    remap: &'a [Option<u32>],
    ty_memo: HashMap<usize, Expr>,
    tm_memo: HashMap<usize, Expr>,
}

fn tr_level(l: &Level) -> Result<KLevel, String> {
    match *l {
        Level::Omega => Err("level ω".into()),
        _ => l
            .as_constant()
            .ok_or_else(|| "universe variable (level polymorphism)".into()),
    }
}

impl<'a> Bridge<'a> {
    fn new(at: usize, remap: &'a [Option<u32>]) -> Self {
        Self {
            at,
            remap,
            ty_memo: HashMap::new(),
            tm_memo: HashMap::new(),
        }
    }

    fn ty(&mut self, t: &KRc<Type>) -> Result<Expr, String> {
        let key = KRc::as_ptr(t) as usize;
        if let Some(e) = self.ty_memo.get(&key) {
            return Ok(e.clone());
        }
        let out = self.ty_node(t)?;
        self.ty_memo.insert(key, out.clone());
        Ok(out)
    }

    fn tm(&mut self, t: &KRc<Term>) -> Result<Expr, String> {
        let key = KRc::as_ptr(t) as usize;
        if let Some(e) = self.tm_memo.get(&key) {
            return Ok(e.clone());
        }
        let out = self.tm_node(t)?;
        self.tm_memo.insert(key, out.clone());
        Ok(out)
    }

    fn global(&mut self, var_g: GlobalVar, subst: &LocalSubst) -> Result<Expr, String> {
        if !matches!(subst.tail, SubstTail::Empty) {
            return Err("global with weakening substitution".into());
        }
        let abs = var_g
            .position(self.at)
            .ok_or_else(|| "global variable out of scope".to_string())?;
        let Some(k0_id) = self.remap.get(abs).copied().flatten() else {
            return Err(format!("depends on refused declaration @{abs}"));
        };
        let mut out = konst(k0_id);
        for arg in &subst.terms {
            let a = self.tm(arg)?;
            out = app(out, a);
        }
        Ok(out)
    }

    fn ty_node(&mut self, t: &Type) -> Result<Expr, String> {
        Ok(match t {
            Type::Nat => rc(Node::Nat),
            Type::Pi { dom, cod, .. } => pi(self.ty(dom)?, self.ty(cod)?),
            Type::Ty(l) => sort(tr_level(l)?),
            Type::El { tm, .. } => self.tm(tm)?,
            Type::Id { ty, lhs, rhs, .. } => {
                rc(Node::Id(self.ty(ty)?, self.tm(lhs)?, self.tm(rhs)?))
            }
            Type::SEq { ty, lhs, rhs, .. } => {
                rc(Node::SEq(self.ty(ty)?, self.tm(lhs)?, self.tm(rhs)?))
            }
            Type::SEmpty { level } => rc(Node::SEmpty(tr_level(level)?)),
            Type::Squash { ty, .. } => rc(Node::Squash(self.ty(ty)?)),
            Type::Sigma { fst: a, snd: b, .. } => sigma(self.ty(a)?, self.ty(b)?),
            Type::Unit { level } => rc(Node::Unit(tr_level(level)?)),
            Type::Empty { level } => rc(Node::Empty(tr_level(level)?)),
            Type::Sum { lhs, rhs, .. } => rc(Node::Sum(self.ty(lhs)?, self.ty(rhs)?)),
            Type::W { shape, pos, .. } => rc(Node::W(self.ty(shape)?, self.ty(pos)?)),
            Type::Vec { level, elem, len } => {
                let l = tr_level(level)?;
                let e = self.ty(elem)?;
                let n = self.tm(len)?;
                mk_vec(l, &e, &n)
            }
            Type::Fin { len } => {
                let n = self.tm(len)?;
                mk_fin(&n)
            }
            Type::Wf { level, shape, arity } => {
                rc(Node::Wf(tr_level(level)?, self.ty(shape)?, self.tm(arity)?))
            }
            Type::DVec { .. } | Type::IWf { .. } => return Err("DVec/IWf (outside K0)".into()),
            Type::M { .. } => return Err("M codata (outside K0)".into()),
            Type::UPi { .. } => return Err("ΠΠ universe polymorphism (outside K0)".into()),
            Type::GlobalTy { .. } => return Err("GlobalTy (modal)".into()),
            Type::CtxPi { .. } | Type::TyPi { .. } => return Err("CtxPi/TyPi (modal)".into()),
            Type::CodeTy { .. } | Type::CodeTm { .. } => return Err("□ code type (modal)".into()),
        })
    }

    fn tm_node(&mut self, t: &Term) -> Result<Expr, String> {
        Ok(match t {
            Term::Var(v) => var(v.0),
            // Type codes collapse directly into Russell Exprs.
            Term::TmNat => rc(Node::Nat),
            Term::TmPi { dom, cod, .. } => pi(self.tm(dom)?, self.tm(cod)?),
            Term::TmTy(l) => sort(tr_level(l)?),
            Term::TmId { ty, lhs, rhs, .. } => {
                rc(Node::Id(self.tm(ty)?, self.tm(lhs)?, self.tm(rhs)?))
            }
            Term::TmSEq { ty, lhs, rhs, .. } => {
                rc(Node::SEq(self.tm(ty)?, self.tm(lhs)?, self.tm(rhs)?))
            }
            Term::TmSEmpty { level } => rc(Node::SEmpty(tr_level(level)?)),
            Term::TmSquash { ty, .. } => rc(Node::Squash(self.tm(ty)?)),
            Term::TmSigma { fst: a, snd: b, .. } => sigma(self.tm(a)?, self.tm(b)?),
            Term::TmUnit { level } => rc(Node::Unit(tr_level(level)?)),
            Term::TmEmpty { level } => rc(Node::Empty(tr_level(level)?)),
            Term::TmSum { lhs, rhs, .. } => rc(Node::Sum(self.tm(lhs)?, self.tm(rhs)?)),
            Term::TmW { shape, pos, .. } => rc(Node::W(self.tm(shape)?, self.tm(pos)?)),
            Term::TmVec { level, elem, len } => {
                let l = tr_level(level)?;
                let e = self.tm(elem)?;
                let n = self.tm(len)?;
                mk_vec(l, &e, &n)
            }
            Term::TmFin { len } => {
                let n = self.tm(len)?;
                mk_fin(&n)
            }
            Term::TmWf { level, shape, arity } => {
                rc(Node::Wf(tr_level(level)?, self.tm(shape)?, self.tm(arity)?))
            }
            Term::TmDVec { .. } | Term::TmIWf { .. } => return Err("TmDVec/TmIWf (outside K0)".into()),
            Term::TmM { .. } => return Err("TmM (outside K0)".into()),

            Term::Zero => rc(Node::Zero),
            Term::NatLit(n) => {
                let val = n
                    .as_u64()
                    .ok_or_else(|| format!("NatLit ({n}) exceeds u64 in K0"))?;
                if val == 0 {
                    rc(Node::Zero)
                } else {
                    rc(Node::NatLit(val))
                }
            }
            Term::Succ(n) => rc(Node::Succ(self.tm(n)?)),
            Term::ElimNat { motive, base, step, scrut, .. } => rc(Node::ElimNat(
                self.ty(motive)?,
                self.tm(base)?,
                self.tm(step)?,
                self.tm(scrut)?,
            )),

            Term::Refl { ty, tm, .. } => rc(Node::Refl(self.ty(ty)?, self.tm(tm)?)),
            Term::J { motive, case, proof, .. } => {
                rc(Node::J(self.ty(motive)?, self.tm(case)?, self.tm(proof)?))
            }
            Term::SRefl { ty, tm, .. } => rc(Node::SRefl(self.ty(ty)?, self.tm(tm)?)),
            Term::ElimSEmpty { motive, scrut, .. } => {
                rc(Node::ElimSEmpty(self.ty(motive)?, self.tm(scrut)?))
            }
            Term::Squash { ty, tm, .. } => rc(Node::MkSquash(self.ty(ty)?, self.tm(tm)?)),
            Term::ElimSquash { motive, case, scrut, .. } => rc(Node::ElimSquash(
                self.ty(motive)?,
                self.tm(case)?,
                self.tm(scrut)?,
            )),
            Term::UnsquashEmpty { scrut, .. } => rc(Node::UnsquashEmpty(self.tm(scrut)?)),

            Term::VecLit { level, elem, zero, one, width, bits } => {
                if !vec_lit_in_range(*width, *bits) {
                    return Err("VecLit out of range".into());
                }
                let chain = KRc::new(vec_lit_chain(level, elem, zero, one, *width, *bits));
                self.tm(&chain)?
            }
            Term::VecItems { level, elem, items, from } => {
                let live = vec_items_live(items, *from).ok_or_else(|| "VecItems out of range".to_string())?;
                let chain = KRc::new(vec_items_chain(level, elem, live));
                self.tm(&chain)?
            }

            Term::Pair { fst_ty, snd_ty, fst: a, snd: b, .. } => {
                pair(self.ty(fst_ty)?, self.ty(snd_ty)?, self.tm(a)?, self.tm(b)?)
            }
            Term::Fst { pair: p, .. } | Term::FstAt { pair: p } => fst(self.tm(p)?),
            Term::Snd { pair: p, .. } | Term::SndAt { pair: p } => snd(self.tm(p)?),
            Term::App { fun, arg, .. } | Term::AppAt { fun, arg } => {
                app(self.tm(fun)?, self.tm(arg)?)
            }
            Term::PairAt { .. } | Term::InlAt { .. } | Term::InrAt { .. } => {
                return Err("unspelled checked intro (PairAt/InlAt/InrAt)".into());
            }

            Term::Triv { level } => rc(Node::Triv(tr_level(level)?)),
            Term::ElimEmpty { motive, scrut, .. } => {
                rc(Node::ElimEmpty(self.ty(motive)?, self.tm(scrut)?))
            }
            Term::Inl { lhs, rhs, val, .. } => {
                rc(Node::Inl(self.ty(lhs)?, self.ty(rhs)?, self.tm(val)?))
            }
            Term::Inr { lhs, rhs, val, .. } => {
                rc(Node::Inr(self.ty(lhs)?, self.ty(rhs)?, self.tm(val)?))
            }
            Term::Case { motive, case_l, case_r, scrut, .. } => rc(Node::Case(
                self.ty(motive)?,
                self.tm(case_l)?,
                self.tm(case_r)?,
                self.tm(scrut)?,
            )),

            Term::Sup { shape_ty, pos_ty, label, children, .. } => rc(Node::Sup(
                self.ty(shape_ty)?,
                self.ty(pos_ty)?,
                self.tm(label)?,
                self.tm(children)?,
            )),
            Term::ElimW { motive, step, scrut, .. } => {
                rc(Node::ElimW(self.ty(motive)?, self.tm(step)?, self.tm(scrut)?))
            }
            Term::Supf { level, shape, arity, label, children } => rc(Node::Supf(
                tr_level(level)?,
                self.ty(shape)?,
                self.tm(arity)?,
                self.tm(label)?,
                self.tm(children)?,
            )),
            Term::ElimWf { motive, step, scrut, .. } => {
                rc(Node::ElimWf(self.ty(motive)?, self.tm(step)?, self.tm(scrut)?))
            }

            Term::Lam { dom, body, .. } => lam(self.ty(dom)?, self.tm(body)?),
            Term::GlobalTm { var: v, subst } => self.global(*v, subst)?,

            Term::Supi { .. } | Term::ElimIWf { .. } => return Err("Supi/ElimIWf (outside K0)".into()),
            Term::Corec { .. } | Term::Out { .. } => return Err("Corec/Out codata (outside K0)".into()),
            Term::ULam { .. } | Term::UApp { .. } => return Err("ULam/UApp (universe poly)".into()),
            Term::CtxLam { .. }
            | Term::CtxApp { .. }
            | Term::TyLam { .. }
            | Term::TyApp { .. }
            | Term::BoxTy { .. }
            | Term::BoxTm { .. }
            | Term::LetBoxTy { .. }
            | Term::LetBoxTm { .. }
            | Term::ElimCodeTy { .. }
            | Term::ElimCodeTm { .. } => return Err("modal term (outside K0)".into()),
        })
    }
}

struct BridgeResult {
    decls: Vec<Decl>,
    refused: Vec<(usize, String, String)>,
}

fn translate_psi(e: &Elaborator) -> BridgeResult {
    let psi: &GlobalCtx = e.psi();
    let total = psi.bindings.len();
    let mut remap: Vec<Option<u32>> = vec![None; total];
    let mut decls = Vec::new();
    let mut refused = Vec::new();

    for abs in 0..total {
        let name = e
            .global_key_at(abs)
            .map(str::to_string)
            .or_else(|| e.generated_key_at(abs))
            .unwrap_or_else(|| format!("g{abs}"));

        let GlobalBinding::Tm { ctx, ty, level, body, .. } = &psi.bindings[abs] else {
            refused.push((abs, name, "context/type global binding".into()));
            continue;
        };
        if ctx.base != CtxBase::Nil {
            refused.push((abs, name, "global over context variable".into()));
            continue;
        }
        let prefix = psi.prefix(abs);
        let proof = body
            .clone()
            .or_else(|| psi.sealed_proof(abs).cloned())
            .or_else(|| e.export_proof(abs).cloned());

        let spelled_ctx: Result<Vec<KRc<Type>>, String> = ctx
            .entries
            .iter()
            .enumerate()
            .map(|(i, entry)| {
                spell_checked_for_export_ty(
                    &prefix,
                    0,
                    Layer::Prog,
                    &ctx.prefix(i),
                    entry.ty.clone(),
                    &entry.level,
                    DEFAULT_FUEL,
                )
                .map_err(|err| format!("ctx spelling: {err:?}"))
            })
            .collect();
        let spelled_ctx = match spelled_ctx {
            Ok(v) => v,
            Err(msg) => {
                refused.push((abs, name, msg));
                continue;
            }
        };

        let spelled_ty = match spell_checked_for_export_ty(
            &prefix,
            0,
            Layer::Prog,
            ctx,
            ty.clone(),
            level,
            DEFAULT_FUEL,
        ) {
            Ok(t) => t,
            Err(err) => {
                refused.push((abs, name, format!("ty spelling: {err:?}")));
                continue;
            }
        };

        let spelled_body = match proof {
            Some(p) => match spell_checked_for_export(
                &prefix,
                0,
                Layer::Code,
                ctx,
                p,
                ty,
                level,
                DEFAULT_FUEL,
            ) {
                Ok(b) => Some(b),
                Err(err) => {
                    refused.push((abs, name, format!("body spelling: {err:?}")));
                    continue;
                }
            },
            None => None,
        };

        let mut bridge = Bridge::new(abs, &remap);
        let tr = (|| -> Result<(Expr, Option<Expr>), String> {
            let mut k_ctx = Vec::with_capacity(spelled_ctx.len());
            for c in &spelled_ctx {
                k_ctx.push(bridge.ty(c)?);
            }
            let mut k_ty = bridge.ty(&spelled_ty)?;
            let mut k_body = match &spelled_body {
                Some(b) => Some(bridge.tm(b)?),
                None => None,
            };
            // Close over any local context entries as Π / λ.
            for dom in k_ctx.into_iter().rev() {
                k_ty = pi(dom.clone(), k_ty);
                k_body = k_body.map(|b| lam(dom, b));
            }
            Ok((k_ty, k_body))
        })();

        match tr {
            Ok((k_ty, k_body)) => {
                let k0_id = decls.len() as u32;
                remap[abs] = Some(k0_id);
                decls.push(Decl {
                    name,
                    ty: k_ty,
                    body: k_body,
                });
            }
            Err(msg) => {
                refused.push((abs, name, msg));
            }
        }
    }

    BridgeResult { decls, refused }
}

fn sweep_file(
    rel_path: &str,
    out_stem: &str,
    fuel_per_decl: u64,
    prune_roots: Option<&[&str]>,
    require_all_verified: bool,
) {
    let root = repo_root();
    let modules = loader::load(
        &root.join(rel_path),
        &[root.join("lib/std"), root.join("lib")],
    )
    .map_err(|e| e.msg)
    .expect("load modules");
    let e = elab_for_export(&modules);
    let bridged = translate_psi(&e);
    if prune_roots.is_none() {
        assert!(
            bridged.refused.is_empty(),
            "{rel_path}: bridge refused {} declarations: {:?}",
            bridged.refused.len(),
            &bridged.refused[..bridged.refused.len().min(10)]
        );
    }

    let to_check = if let Some(root_names) = prune_roots {
        let root_ids: Vec<usize> = root_names
            .iter()
            .map(|name| {
                bridged
                    .decls
                    .iter()
                    .position(|d| d.name == *name)
                    .unwrap_or_else(|| panic!("{rel_path}: root `{name}` not found"))
            })
            .collect();
        prune(&bridged.decls, &root_ids)
    } else {
        bridged.decls
    };

    // Round-trip through `.k0` wire format (with structural hash-consing).
    let wire_text = encode(&to_check);
    if let Some(dir) = std::env::var_os("HEATHER_K0_OUT") {
        let dir = PathBuf::from(dir);
        std::fs::create_dir_all(&dir).expect("create HEATHER_K0_OUT");
        std::fs::write(dir.join(format!("{out_stem}.k0")), &wire_text).expect("write .k0");
    }
    let decoded = decode(&wire_text).expect("wire decode");
    assert_eq!(decoded.len(), to_check.len());

    let report = check_env(
        &decoded,
        CheckConfig {
            fuel_per_decl,
            allow_axioms: false,
        },
    );

    let rejected: Vec<_> = report
        .statuses
        .iter()
        .enumerate()
        .filter_map(|(i, s)| match s {
            DeclStatus::Rejected(err) => Some((i, &decoded[i].name, err)),
            _ => None,
        })
        .collect();
    let skipped_fuel: Vec<_> = report
        .statuses
        .iter()
        .enumerate()
        .filter_map(|(i, s)| matches!(s, DeclStatus::SkippedFuel).then_some((i, &decoded[i].name)))
        .collect();

    eprintln!(
        "K0 sweep {out_stem} ({rel_path}): {} decls, {} verified, {} skipped-fuel, {} skipped-dep, {} rejected, wire {} bytes",
        decoded.len(),
        report.verified_count(),
        skipped_fuel.len(),
        report.skipped_dep_count(),
        report.rejected_count(),
        wire_text.len(),
    );
    if !skipped_fuel.is_empty() {
        eprintln!(
            "  skipped-fuel (first 10): {:?}",
            &skipped_fuel[..skipped_fuel.len().min(10)]
        );
    }
    assert!(
        rejected.is_empty(),
        "{rel_path}: K0 rejected {} declarations (first 5): {:?}",
        rejected.len(),
        &rejected[..rejected.len().min(5)]
    );
    if require_all_verified {
        assert_eq!(
            report.verified_count(),
            decoded.len(),
            "{rel_path}: unexpected non-verified decls ({} fuel, {} dep)",
            report.skipped_fuel_count(),
            report.skipped_dep_count(),
        );
    }
    if let Some(root_names) = prune_roots {
        for name in root_names {
            let idx = decoded.iter().position(|d| d.name == *name).unwrap();
            assert_eq!(
                report.statuses[idx],
                DeclStatus::Verified,
                "root theorem {name} was not verified by K0"
            );
        }
    }
}

#[test]
fn k0_checks_std_list_closure() {
    sweep_file("lib/std/data/list.hthr", "std_list", 5_000_000, None, true);
}

#[test]
fn k0_checks_kernel_model_pruned() {
    let roots = [
        "kernel_reduction::Tm::whnf_inst",
        "kernel_reduction::Tm::whnf_inst_settled",
        "kernel_runs::Tm::fold_affine",
        "kernel_runs::Tm::fold_affine_peeled",
        "kernel_runs::Tm::fold_sync",
    ];
    sweep_file(
        "lib/kernel_model/kernel_runs.hthr",
        "kernel_model",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_itree_w_types_pruned() {
    // Exercises tier-2 W-types (`Sup`, `ElimW`) via the ITree monad laws.
    let roots = [
        "itree::ITree::bind_ret_r",
        "itree::ITree::bind_assoc",
        "itree::ITree::map_id",
    ];
    sweep_file(
        "lib/std/itree/itree.hthr",
        "std_itree",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_world_squash_pruned() {
    // Exercises `Squash`, `MkSquash`, `ElimSquash`, and `UnsquashEmpty`.
    let roots = ["world::Squash::exit", "world::Trunc::exit_dec"];
    sweep_file(
        "lib/std/core/world.hthr",
        "std_world",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_semiring_pruned() {
    // Exercises relation-indexed algebraic structures (`Semiring`, `Ring`, `Int` casts).
    let roots = [
        "semiring::Semiring::mul_sum_l",
        "semiring::Ring::neg_mul_neg",
        "semiring::Ring::int_cast_mul",
    ];
    sweep_file(
        "lib/std/algebra/semiring.hthr",
        "std_semiring",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_utf8_pruned() {
    // Exercises bitvector-heavy certified UTF-8 codec including `2^11 = 2048`
    // (`encode_2_of`, regression test for iterative `Nat` conversion).
    // Note: full `utf8::toString_ofString` transitively hits `0x110000`
    // (`decode_char_encode_width`), which soundly skips via fuel-skipping
    // with 0 rejections in both Rust `k0_check` and Lean `k0_lean`.
    let roots = [
        "utf8::decode_step",
        "utf8::encode_2_of",
    ];
    sweep_file(
        "lib/std/text/utf8.hthr",
        "std_utf8",
        5_000_000,
        Some(&roots),
        true,
    );
}

#[test]
fn k0_checks_x86_64_asm_runs_pruned() {
    // Exercises Heather's verified x86_64 machine & fetched-code assembly semantics
    // (`Site::runs_jump`, `Test::jcc_reads`, `ConditionCode::negate_holds`).
    let roots = [
        "x86_64_asm_runs::Site::runs_jump",
        "x86_64_asm_runs::Test::jcc_reads",
        "x86_64_asm_runs::ConditionCode::negate_holds",
    ];
    sweep_file(
        "lib/std/arch/x86_64/x86_64_asm_runs.hthr",
        "std_x86_64_asm_runs",
        5_000_000,
        Some(&roots),
        true,
    );
}
