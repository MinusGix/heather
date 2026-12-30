(* The wrapper can use any implementation meeting the actual Clight calling
   convention and return judgment. Instantiate this rule with the export. *)
From Coq Require Import List ZArith.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Globalenvs Clight ClightBigstep Clightdefs.
Require Import compress Bound.
Import ListNotations.
Local Open Scope Z_scope.

Lemma call_bound (ge: genv) (m: mem) (n y: int64) (b: block) (fd: Clight.fundef)
    (symbol: Genv.find_symbol ge _compressBound_z = Some b)
    (resolved: Genv.find_funct_ptr ge b = Some fd)
    (ty: type_of_fundef fd = Tfunction [tulong] tulong cc_default)
    (returns: Clight2.eval_funcall ge m fd [Vlong n] E0 m (Vlong y)) :
  Clight2.eval_funcall ge m (Internal f_compressBound) [Vlong n] E0 m (Vlong y).
Proof.
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + constructor.
    + constructor; [simpl; tauto | constructor].
    + unfold list_disjoint. simpl. intros x z H G. destruct H as [<-|[]].
      destruct G as [<-|[<-|[<-|[]]]]; discriminate.
    + constructor.
    + reflexivity.
  - cbn [f_compressBound fn_body].
    eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * eapply exec_Scall with (tyargs:=[tulong]) (tyres:=tulong) (cconv:=cc_default)
          (vf:=Vptr b Ptrofs.zero) (vargs:=[Vlong n]) (f:=fd) (vres:=Vlong y).
        -- reflexivity.
        -- eapply eval_Elvalue.
           ++ eapply eval_Evar_global; [reflexivity|exact symbol].
           ++ apply deref_loc_reference. reflexivity.
        -- eapply eval_Econs; [evaluate|reflexivity|constructor].
        -- rewrite Genv.find_funct_find_funct_ptr. exact resolved.
        -- exact ty.
        -- exact returns.
      * eapply exec_Sset. evaluate.
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * eapply exec_Sifthenelse with (v1:=Val.of_bool (negb (Int64.eq y y))) (b:=false).
        -- evaluate.
        -- rewrite Int64.eq_true. reflexivity.
        -- eapply exec_Sset. evaluate.
      * eapply exec_Sreturn_some. evaluate.
  - split; [discriminate|reflexivity].
  - reflexivity.
Qed.

Theorem compressBound_saturates (m: mem) (n: int64) :
  Clight2.eval_funcall (Clight.globalenv prog) m (Internal f_compressBound) [Vlong n] E0 m
    (Vlong (Int64.repr (Z.min Int64.max_unsigned (formula (Int64.unsigned n))))).
Proof.
  eapply call_bound with (fd:=Internal f_compressBound_z).
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - apply compressBound_z_saturates.
Qed.

Print Assumptions compressBound_saturates.
