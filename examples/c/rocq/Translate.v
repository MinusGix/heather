(* Two clightgen exports of exactly the selected definitions. CompCert
   defines Int.neg on all words, including the most negative value. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require original edited.
Import ListNotations.
Local Open Scope Z_scope.

Ltac expression :=
  lazymatch goal with
  | |- eval_expr _ _ _ _ (Ebinop _ _ _ _) _ =>
    eapply eval_Ebinop; [expression | expression | reflexivity]
  | |- eval_expr _ _ _ _ (Eunop _ _ _) _ =>
    eapply eval_Eunop; [expression | reflexivity]
  | |- eval_expr _ _ _ _ (Ecast _ _) _ =>
    eapply eval_Ecast; [expression | reflexivity]
  | |- eval_expr _ _ _ _ (Econst_int _ _) _ => apply eval_Econst_int
  | |- eval_expr _ _ _ _ (Etempvar _ _) _ => apply eval_Etempvar; reflexivity
  end.

(* Bind the sole parameter, evaluate the selected arm into the
   temporary introduced by SimplExpr, and return the evaluated result. *)
Ltac run f tmp cond yes no :=
  eapply eval_funcall_internal;
  [ eapply function_entry2_intro;
    [ constructor | constructor; [simpl; tauto | constructor]
    | unfold list_disjoint; simpl; intros x y H G; destruct H as [<-|[]];
      destruct G as [<-|[]]; discriminate
    | constructor | reflexivity ]
  | cbn [f fn_body];
    lazymatch goal with
    | |- exec_stmt _ _ _ ?le _ _ _ _ _ _ =>
      eapply exec_Sseq_1 with (t1:=E0) (t2:=E0)
        (le1:=PTree.set tmp (Vint (if cond then yes else no)) le)
    end;
    [ eapply exec_Sifthenelse with (v1:=Val.of_bool cond) (b:=cond);
      [expression | destruct cond; reflexivity | destruct cond; eapply exec_Sset; expression]
    | eapply exec_Sreturn_some; expression ]
  | split; [discriminate | reflexivity]
  | reflexivity ].

Definition first (i: int) := if Int.cmp Cle i Int.zero then i else Int.neg i.
Definition second (i: int) :=
  Int.neg (if Int.cmp Clt i Int.zero then Int.neg i else i).

Lemma before (ge: genv) m i :
  Clight2.eval_funcall ge m (Internal original.f_uv_translate_sys_error) [Vint i] E0 m (Vint (first i)).
Proof.
  run original.f_uv_translate_sys_error original._t'1 (Int.cmp Cle i Int.zero) i (Int.neg i).
Qed.

Lemma after (ge: genv) m i :
  Clight2.eval_funcall ge m (Internal edited.f_uv_translate_sys_error) [Vint i] E0 m (Vint (second i)).
Proof.
  run edited.f_uv_translate_sys_error edited._t'1 (Int.cmp Clt i Int.zero) (Int.neg i) i.
Qed.

Lemma same i :
  first i = Int.repr (- Z.abs (Int.signed i)) /\ second i = first i.
Proof.
  unfold first, second, Int.cmp, Int.lt. rewrite Int.signed_zero.
  replace (Int.neg i) with (Int.repr (- Int.signed i)) by now rewrite <- Int.neg_repr, Int.repr_signed.
  destruct (zlt 0 (Int.signed i)); destruct (zlt (Int.signed i) 0); try lia; cbn [negb].
  - rewrite Z.abs_eq by lia. split; [reflexivity|]. now rewrite <- Int.neg_repr, Int.repr_signed.
  - rewrite Z.abs_neq by lia. rewrite Z.opp_involutive, Int.repr_signed, Int.neg_repr, Z.opp_involutive.
    split; now rewrite ?Int.repr_signed.
  - assert (i = Int.zero) by (rewrite <- (Int.repr_signed i); replace (Int.signed i) with 0 by lia; reflexivity).
    subst i. split; vm_compute; reflexivity.
Qed.

Theorem both m i :
  let r := Vint (Int.repr (- Z.abs (Int.signed i))) in
  Clight2.eval_funcall (Clight.globalenv original.prog) m
    (Internal original.f_uv_translate_sys_error) [Vint i] E0 m r /\
  Clight2.eval_funcall (Clight.globalenv edited.prog) m
    (Internal edited.f_uv_translate_sys_error) [Vint i] E0 m r.
Proof.
  cbn zeta. destruct (same i) as [A B]. rewrite <- A.
  split; [apply before|rewrite <- B; apply after].
Qed.

(* Representability of the mathematical intermediate is a separate question. *)
Theorem intermediate i :
  (Int.min_signed <= Z.abs (Int.signed i) <= Int.max_signed <->
    Int.signed i <> Int.min_signed) /\
  Int.min_signed <= - Z.abs (Int.signed i) <= Int.max_signed.
Proof.
  pose proof (Int.signed_range i).
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  destruct (Z.abs_spec (Int.signed i)); lia.
Qed.
