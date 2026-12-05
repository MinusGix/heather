//! The one table of **which child of which node sits under which binders**.
//!
//! Three walks have to agree on it, and a disagreement between any two is a
//! silently wrong term:
//!
//! - the generic traversal behind every substitution and shift (`subst.rs`,
//!   `map_type_opt` / `map_term_opt`), which adds a child's binders to its
//!   [`Depths`](crate::subst::Depths) before it descends;
//! - the walk that computes a node's local footprint (`bounds.rs`,
//!   `Walk::compute_type` / `Walk::compute_term_ref`), whose answer lets
//!   that traversal skip the node without looking;
//! - the loop that maps a deep data spine (`subst.rs`, `sub_tm_spine_opt`),
//!   which rebuilds a node around one child it has already mapped.
//!
//! They used to restate the counts, and "must stay identical" was a comment
//! (`issues/kernel-binder-count-tables.md`). Here each is written once, as
//! data, and each walk is **generated** from it: the tables below are
//! macros that hand their rows to a callback macro, and the three walks are
//! three callbacks. A variant added to `Type` or `Term` without a row fails
//! to compile in every walk at once (their `match`es are exhaustive), and a
//! row has one binder count per child for all of them to read.
//!
//! ## Reading a row
//!
//! `Variant { field: kind, … }`, the fields in the order the traversal
//! visits them (the order occurrences are numbered in,
//! `Type::abstract_local_at`). A kind says what the child is and where it
//! lives:
//!
//! | kind | the child |
//! |---|---|
//! | `ty`, `tm` | a type / term in the node's own scope |
//! | `ty[u, g, l]`, `tm[u, g, l]` | one under `u` universe, `g` global and `l` local binders of the node |
//! | `spine` | a `tm` that [`crate::term::spine_child`] may name: a deep value nests through it |
//! | `opt_ty` | an optional type annotation in the node's own scope |
//! | `lv` | a universe level in the node's own scope |
//! | `lv_under[u]` | a level under `u` universe binders of the node |
//! | `levels` | a list of `lv` |
//! | `other_ty`, `other_tm`, `other_ctx` | a type / term / context of **another local scope** (boxed code, a contextual type's parts, a `letbox`'s or recursor's annotations): the local operations leave it alone, the others descend with the local depth reset |
//! | `iwf_sig`, `m_sig`, `motives` | a shared bundle with a table of its own below |
//! | `branches` | the code recursor's branches, whose depths are `rec::BRANCH_DEPTHS` |
//! | `copy` | plain data no walk maps |
//!
//! A count may read an earlier `copy` field of the same row (`*num_vars`).
//!
//! ## What is not in the tables
//!
//! The leaves and the forms a walk treats in a way of its own, which each
//! walk's `match` spells before the generated arms: tuple variants (`Ty`,
//! `Succ`, `BoxTy`, …, none of which binds), `Var`, the references
//! `GlobalTy` / `GlobalTm` (a hook per walk), and `VecItems` (a loop over a
//! window). None has a binder count to restate.

/// The rows for [`crate::term::Type`]. `$cb! { $pre… @shape rows… }`.
macro_rules! type_shape {
    ($cb:ident ! { $($pre:tt)* }) => {
        $cb! { $($pre)* @shape
            Pi { dom_level: lv, cod_level: lv, dom: ty, cod: ty[0, 0, 1] }
            UPi { num_vars: copy, level: lv_under[*num_vars], body: ty[*num_vars, 0, 0] }
            El { level: lv, tm: tm }
            Id { level: lv, ty: ty, lhs: tm, rhs: tm }
            SEq { level: lv, ty: ty, lhs: tm, rhs: tm }
            SEmpty { level: lv }
            Squash { level: lv, ty: ty }
            Sigma { fst_level: lv, snd_level: lv, fst: ty, snd: ty[0, 0, 1] }
            Unit { level: lv }
            Empty { level: lv }
            Sum { lhs_level: lv, rhs_level: lv, lhs: ty, rhs: ty }
            // Vec/Fin (extension): the length is a *term* in Γ, so it takes
            // the same depth as the element type: no binder anywhere.
            Vec { level: lv, elem: ty, len: tm }
            Fin { len: tm }
            // Wf: `arity` is a term under the shape binder `x : S`.
            Wf { level: lv, shape: ty, arity: tm[0, 0, 1] }
            W { shape_level: lv, pos_level: lv, shape: ty, pos: ty[0, 0, 1] }
            // DVec: the family is a type under `i : Fin len`.
            DVec { level: lv, len: tm, fam: ty[0, 0, 1] }
            IWf { sig: iwf_sig, index: tm }
            M { sig: m_sig, index: tm }
            CtxPi { level: lv, body: ty[0, 1, 0] }
            TyPi { ctx: other_ctx_box, arg_level: lv, body_level: lv, body: ty[0, 1, 0] }
            CodeTy { ctx: other_ctx, level: lv }
            CodeTm { ctx: other_ctx, ty: other_ty, level: lv }
        }
    };
}
pub(crate) use type_shape;

/// The rows for [`crate::term::Term`]. `$cb! { $pre… @shape rows… }`.
macro_rules! term_shape {
    ($cb:ident ! { $($pre:tt)* }) => {
        $cb! { $($pre)* @shape
            // The codes of the type formers: a code's binder is its
            // former's.
            TmPi { dom_level: lv, cod_level: lv, dom: tm, cod: tm[0, 0, 1] }
            TmId { level: lv, ty: tm, lhs: tm, rhs: tm }
            TmSEq { level: lv, ty: tm, lhs: tm, rhs: tm }
            TmSEmpty { level: lv }
            TmSquash { level: lv, ty: tm }
            TmSigma { fst_level: lv, snd_level: lv, fst: tm, snd: tm[0, 0, 1] }
            TmUnit { level: lv }
            TmEmpty { level: lv }
            TmSum { lhs_level: lv, rhs_level: lv, lhs: tm, rhs: tm }
            TmW { shape_level: lv, pos_level: lv, shape: tm, pos: tm[0, 0, 1] }
            TmVec { level: lv, elem: tm, len: tm }
            TmFin { len: tm }
            TmWf { level: lv, shape: tm, arity: tm[0, 0, 1] }
            TmDVec { level: lv, len: tm, fam: tm[0, 0, 1] }
            // `arity` and `out` under `x : S`, `child` under `x, i`.
            TmIWf {
                level: lv, idx_level: lv, idx: tm, shape: tm,
                arity: tm[0, 0, 1], out: tm[0, 0, 1], child: tm[0, 0, 2], index: tm,
            }
            // `shape` under `i`, `pos` under `i, s`, `next` under `i, s, p`.
            TmM {
                level: lv, pos_level: lv, idx_level: lv, idx: tm,
                shape: tm[0, 0, 1], pos: tm[0, 0, 2], next: tm[0, 0, 3], index: tm,
            }

            ElimNat { level: lv, motive: ty[0, 0, 1], base: tm, step: tm[0, 0, 2], scrut: tm }
            Refl { level: lv, ty: ty, tm: tm }
            J {
                ty_level: lv, motive_level: lv, ty: ty, lhs: tm,
                motive: ty[0, 0, 2], case: tm, rhs: tm, proof: tm,
            }
            SRefl { level: lv, ty: ty, tm: tm }
            Squash { level: lv, ty: ty, tm: tm }
            ElimSEmpty { level: lv, scrut_level: lv, motive: ty[0, 0, 1], scrut: tm }
            ElimSquash {
                src_level: lv, dst_level: lv, src_ty: ty,
                motive: ty[0, 0, 1], case: tm[0, 0, 1], scrut: tm,
            }
            UnsquashEmpty { level: lv, scrut: tm }
            Pair {
                fst_level: lv, snd_level: lv, fst_ty: ty, snd_ty: ty[0, 0, 1],
                fst: spine, snd: spine,
            }
            VecLit { level: lv, elem: ty, zero: tm, one: tm, width: copy, bits: copy }
            Fst { fst_level: lv, snd_level: lv, fst_ty: ty, snd_ty: ty[0, 0, 1], pair: tm }
            Snd { fst_level: lv, snd_level: lv, fst_ty: ty, snd_ty: ty[0, 0, 1], pair: tm }

            // The checked spellings (docs/elaborator/intro-by-type-design.md):
            // one type annotation each and **no binder in it**. `snd_ty`
            // bound one, `T` binds none.
            PairAt { ty: opt_ty, fst: spine, snd: spine }
            InlAt { ty: opt_ty, val: spine }
            InrAt { ty: opt_ty, val: spine }
            FstAt { pair: tm }
            SndAt { pair: tm }
            AppAt { fun: tm, arg: spine }

            Triv { level: lv }
            ElimEmpty { level: lv, scrut_level: lv, motive: ty[0, 0, 1], scrut: tm }
            Inl { lhs_level: lv, rhs_level: lv, lhs: ty, rhs: ty, val: spine }
            Inr { lhs_level: lv, rhs_level: lv, lhs: ty, rhs: ty, val: spine }
            Case {
                lhs_level: lv, rhs_level: lv, motive_level: lv, lhs: ty, rhs: ty,
                motive: ty[0, 0, 1], case_l: tm[0, 0, 1], case_r: tm[0, 0, 1], scrut: tm,
            }
            Sup {
                shape_level: lv, pos_level: lv, shape_ty: ty, pos_ty: ty[0, 0, 1],
                label: tm, children: tm,
            }
            ElimW {
                shape_level: lv, pos_level: lv, motive_level: lv, shape: ty,
                pos: ty[0, 0, 1], motive: ty[0, 0, 1], step: tm[0, 0, 3], scrut: tm,
            }
            // sup_f / elim_Wf: `arity` binds `x : S`, `motive` binds
            // `z : Wf`, and the step binds three (a, cs, ih), as `elim_W`'s.
            Supf { level: lv, shape: ty, arity: tm[0, 0, 1], label: tm, children: spine }
            ElimWf {
                level: lv, motive_level: lv, shape: ty, arity: tm[0, 0, 1],
                motive: ty[0, 0, 1], step: tm[0, 0, 3], scrut: tm,
            }
            // sup_i / elim_IWf: the signature as `IWf`'s; the motive binds
            // `j, z`, the step `a, cs, ih`.
            Supi { sig: iwf_sig, label: tm, children: spine }
            ElimIWf {
                sig: iwf_sig, motive_level: lv, motive: ty[0, 0, 2], step: tm[0, 0, 3],
                index: tm, scrut: tm,
            }
            // corec / out: the signature as `M`'s; the carrier binds `i`,
            // the step `i, x`.
            Corec {
                sig: m_sig, carrier_level: lv, carrier: ty[0, 0, 1], step: tm[0, 0, 2],
                index: tm, seed: tm,
            }
            Out { sig: m_sig, index: tm, scrut: tm }

            Lam { dom_level: lv, cod_level: lv, dom: ty, body: tm[0, 0, 1] }
            App { fun: tm, dom_level: lv, cod_level: lv, dom: ty, cod: ty[0, 0, 1], arg: spine }
            ULam { num_vars: copy, level: lv_under[*num_vars], body: tm[*num_vars, 0, 0] }
            UApp { fun: tm, levels: levels }
            CtxLam { level: lv, body: tm[0, 1, 0] }
            CtxApp { fun: tm, ctx: other_ctx }
            TyLam { ctx: other_ctx, arg_level: lv, body_level: lv, body: tm[0, 1, 0] }
            TyApp { fun: tm, arg: other_ty }
            // letbox: the motive binds the scrutinee (a local), the body
            // the unboxed code (a global).
            LetBoxTy {
                motive_level: lv, code_level: lv, ctx: other_ctx,
                motive: ty[0, 0, 1], body: tm[0, 1, 0], scrut: tm,
            }
            LetBoxTm {
                motive_level: lv, code_level: lv, ctx: other_ctx, ty: other_ty,
                motive: ty[0, 0, 1], body: tm[0, 1, 0], scrut: tm,
            }
            ElimCodeTy {
                ty_motive_level: lv, tm_motive_level: lv, motives: motives, branches: branches,
                code_level: lv, ctx: other_ctx, scrut: tm,
            }
            ElimCodeTm {
                ty_motive_level: lv, tm_motive_level: lv, motives: motives, branches: branches,
                code_level: lv, ctx: other_ctx, ty: other_ty, scrut: tm,
            }
        }
    };
}
pub(crate) use term_shape;

/// The row for [`crate::term::IWfSig`]
/// (`docs/kernel/iwf-former-design.md` §1.2): `arity` and `out` under
/// `x : S`, `child` under `x, i`.
macro_rules! iwf_sig_shape {
    ($cb:ident ! { $($pre:tt)* }) => {
        $cb! { $($pre)* @shape
            IWfSig {
                level: lv, idx_level: lv, idx: ty, shape: ty,
                arity: tm[0, 0, 1], out: tm[0, 0, 1], child: tm[0, 0, 2],
            }
        }
    };
}
pub(crate) use iwf_sig_shape;

/// The row for [`crate::term::MSig`]
/// (`docs/kernel/kernel-coinduction-design.md` §1.1): `shape` under `i`,
/// `pos` under `i, s`, `next` under `i, s, p`.
macro_rules! m_sig_shape {
    ($cb:ident ! { $($pre:tt)* }) => {
        $cb! { $($pre)* @shape
            MSig {
                level: lv, pos_level: lv, idx_level: lv, idx: ty,
                shape: ty[0, 0, 1], pos: ty[0, 0, 2], next: tm[0, 0, 3],
            }
        }
    };
}
pub(crate) use m_sig_shape;

/// The row for [`crate::term::Motives`], the code recursors' motive
/// telescopes (ch. 04): `(ℓ, g, x_T. M_Typ)` and `(ℓ, g, U_T, x_t. M_Trm)`.
macro_rules! motives_shape {
    ($cb:ident ! { $($pre:tt)* }) => {
        $cb! { $($pre)* @shape
            Motives { ty_motive: ty[1, 1, 1], tm_motive: ty[1, 2, 1] }
        }
    };
}
pub(crate) use motives_shape;
