(* Independent check on clightgen's unmodified export of compress.c from
   zlib 1.3.2. Clight2 binds parameters as temporaries. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import compress.
Import ListNotations.
Local Open Scope Z_scope.

Definition total (n: int64) : int64 :=
  Int64.add
    (Int64.add
      (Int64.add
        (Int64.add n (Int64.shru n (Int64.repr 12)))
        (Int64.shru n (Int64.repr 14)))
      (Int64.shru n (Int64.repr 25)))
    (Int64.repr 13).

Ltac evaluate :=
  lazymatch goal with
  | |- eval_expr _ _ _ _ (Ebinop _ _ _ _) _ =>
    eapply eval_Ebinop; [evaluate | evaluate | reflexivity]
  | |- eval_expr _ _ _ _ (Ecast _ _) _ =>
    eapply eval_Ecast; [evaluate | reflexivity]
  | |- eval_expr _ _ _ _ (Eunop _ _ _) _ =>
    eapply eval_Eunop; [evaluate | reflexivity]
  | |- eval_expr _ _ _ _ (Econst_int _ _) _ => apply eval_Econst_int
  | |- eval_expr _ _ _ _ (Etempvar _ _) _ => apply eval_Etempvar; reflexivity
  end.

Lemma executes (ge: genv) (m: mem) (n: int64) :
  Clight2.eval_funcall ge m (Internal f_compressBound_z) [Vlong n] E0 m
    (Vlong (if Int64.ltu (total n) n then Int64.mone else total n)).
Proof.
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + constructor.
    + constructor; [simpl; tauto | constructor].
    + unfold list_disjoint. simpl. intros x y H G. destruct H as [<-|[]].
      destruct G as [<-|[<-|[]]]; discriminate.
    + constructor.
    + reflexivity.
  - cbn [f_compressBound_z fn_body].
    eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + apply exec_Sset with (v := Vlong (total n)). evaluate.
    + lazymatch goal with
      | |- exec_stmt _ _ _ ?le _ _ _ _ _ _ =>
        eapply exec_Sseq_1 with (t1:=E0) (t2:=E0)
          (le1:=PTree.set _t'1 (Vlong (if Int64.ltu (total n) n then Int64.mone else total n)) le)
      end.
      * eapply exec_Sifthenelse with
          (v1 := Val.of_bool (Int64.ltu (total n) n)) (b := Int64.ltu (total n) n).
        -- evaluate.
        -- destruct (Int64.ltu (total n) n); reflexivity.
        -- destruct (Int64.ltu (total n) n); eapply exec_Sset; evaluate.
      * eapply exec_Sreturn_some. evaluate.
  - split; [discriminate | reflexivity].
  - reflexivity.
Qed.

Definition formula (x: Z) : Z := x + x / 4096 + x / 16384 + x / 33554432 + 13.

Lemma total_mod (n: int64) :
  Int64.unsigned (total n) = formula (Int64.unsigned n) mod Int64.modulus.
Proof.
  unfold total, formula.
  repeat rewrite Int64.shru_div_two_p.
  change (two_p (Int64.unsigned (Int64.repr 12))) with 4096.
  change (two_p (Int64.unsigned (Int64.repr 14))) with 16384.
  change (two_p (Int64.unsigned (Int64.repr 25))) with 33554432.
  rewrite <- (Int64.repr_unsigned n) at 1.
  unfold Int64.add. repeat rewrite Int64.unsigned_repr_eq.
  set (x := Int64.unsigned n).
  rewrite <- (Zplus_mod x (x / 4096)).
  rewrite <- (Zplus_mod (x + x / 4096) (x / 16384)).
  rewrite <- (Zplus_mod (x + x / 4096 + x / 16384) (x / 33554432)).
  rewrite <- Zplus_mod.
  reflexivity.
Qed.

Lemma wrap_test x t d :
  0 <= x < d -> x <= t < x + d -> (t mod d < x <-> d <= t).
Proof.
  intros H Ht. destruct (Z_lt_ge_dec t d).
  - rewrite Z.mod_small by lia. lia.
  - assert (t - d = t mod d).
    { apply (Z.mod_unique t d 1); lia. }
    lia.
Qed.

Lemma clamp (n: int64) :
  (if Int64.ltu (total n) n then Int64.mone else total n) =
  Int64.repr (Z.min Int64.max_unsigned (formula (Int64.unsigned n))).
Proof.
  pose proof (Int64.unsigned_range n) as range.
  unfold Int64.ltu. rewrite total_mod.
  change Int64.modulus with 18446744073709551616 in *.
  change Int64.max_unsigned with 18446744073709551615.
  assert (Hdiv: forall d, 4 <= d -> 0 <= Int64.unsigned n / d < 4611686018427387904).
  { intros d Hd. split.
    - apply Z.div_pos; lia.
    - apply Z.div_lt_upper_bound; lia. }
  pose proof (Hdiv 4096 ltac:(lia)).
  pose proof (Hdiv 16384 ltac:(lia)).
  pose proof (Hdiv 33554432 ltac:(lia)).
  assert (Ht: Int64.unsigned n <= formula (Int64.unsigned n) <
          Int64.unsigned n + 18446744073709551616) by (unfold formula; lia).
  pose proof (wrap_test _ _ _ range Ht).
  destruct (zlt _ _).
  - rewrite Z.min_l by lia. rewrite <- (Int64.repr_unsigned Int64.mone), Int64.unsigned_mone. reflexivity.
  - rewrite Z.min_r by lia.
    rewrite <- (Int64.repr_unsigned (total n)), total_mod.
    change Int64.modulus with 18446744073709551616. rewrite Z.mod_small by lia.
    reflexivity.
Qed.

Theorem compressBound_z_saturates (ge: genv) (m: mem) (n: int64) :
  Clight2.eval_funcall ge m (Internal f_compressBound_z) [Vlong n] E0 m
    (Vlong (Int64.repr (Z.min Int64.max_unsigned (formula (Int64.unsigned n))))).
Proof. rewrite <- clamp. apply executes. Qed.

Print Assumptions compressBound_z_saturates.
