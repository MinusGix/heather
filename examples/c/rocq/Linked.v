(* Three separate translation units. Compute the symbol and body lookups
   on their linked definitions and prove that the Clight linker succeeds. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Globalenvs Clight ClightBigstep Clightdefs Linking.
Require Import copy_find.
Require copy_bytes find_byte.
Import ListNotations.
Local Open Scope Z_scope.

Definition image := AST.program Clight.fundef type.

(* No structs or unions occur in these files. Projecting definitions
   lets us evaluate symbol lookups without reducing a proof about the
   construction of the composite environment. *)
Local Transparent Ctypes.Linker_program.

Lemma link_plain (x y: Clight.program) (raw: image)
    (hx: prog_types x = []) (hy: prog_types y = [])
    (h: link (program_of_program x) (program_of_program y) = Some raw) :
  exists p: Clight.program,
    link x y = Some p /\ program_of_program p = raw /\ prog_types p = [].
Proof.
  change (exists p, Ctypes.link_program x y = Some p /\ program_of_program p = raw /\ prog_types p = []).
  unfold Ctypes.link_program. rewrite h.
  destruct (lift_option (link (prog_types x) (prog_types y))) as [[typs EQ]|EQ].
  - destruct (link_build_composite_env (prog_types x) (prog_types y) typs
        (prog_comp_env x) (prog_comp_env y) (prog_comp_env_eq x)
        (prog_comp_env_eq y) EQ) as (env & P & Q & R).
    eexists. split; [reflexivity |]. split.
    + destruct raw. reflexivity.
    + simpl. rewrite hx, hy in EQ. inversion EQ. reflexivity.
  - rewrite hx, hy in EQ. discriminate.
Qed.

Local Opaque Ctypes.Linker_program.

Definition lookup (p: image) (name: ident) : option Clight.fundef :=
  let ge := Genv.globalenv p in
  match Genv.find_symbol ge name with
  | Some b => Genv.find_funct_ptr ge b
  | None => None
  end.

Definition calls (p: image) :=
  lookup p _copy_find = Some (Internal f_copy_find) /\
  lookup p _copy_bytes = Some (Internal copy_bytes.f_copy_bytes) /\
  lookup p _find_byte = Some (Internal find_byte.f_find_byte).

Definition objects : option image :=
  link (program_of_program copy_bytes.prog) (program_of_program find_byte.prog).

Lemma resolved :
  match objects with
  | Some lib =>
    match link (program_of_program copy_find.prog) lib with
    | Some p => calls p
    | None => False
    end
  | None => False
  end.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition linked (p: Clight.program) :=
  (exists lib, link copy_bytes.prog find_byte.prog = Some lib /\
               link copy_find.prog lib = Some p) /\ calls (program_of_program p).

Theorem assembled : exists p, linked p.
Proof.
  pose proof resolved as found.
  destruct objects as [lib|] eqn:hl; [|contradiction].
  destruct (link (program_of_program copy_find.prog) lib) as [raw|] eqn:hr;
    [|contradiction].
  destruct (link_plain copy_bytes.prog find_byte.prog lib eq_refl eq_refl hl)
    as (both & hb & image_eq & types).
  rewrite <- image_eq in hr.
  destruct (link_plain copy_find.prog both raw eq_refl types hr)
    as (p & hp & he & _).
  exists p. split.
  - exists both. exact (conj hb hp).
  - rewrite he. exact found.
Qed.

Lemma address (p: Clight.program) name fd (h: lookup (program_of_program p) name = Some fd) :
  exists b, Genv.find_symbol (Clight.globalenv p) name = Some b /\
            Genv.find_funct_ptr (Clight.globalenv p) b = Some fd.
Proof.
  change (match Genv.find_symbol (Clight.globalenv p) name with
          | Some b => Genv.find_funct_ptr (Clight.globalenv p) b
          | None => None
          end = Some fd) in h.
  destruct (Genv.find_symbol (Clight.globalenv p) name) as [b|];
    [|discriminate].
  exists b. exact (conj eq_refl h).
Qed.

Print Assumptions assembled.
