(* zlib 1.3.2, gzlib.c. The actual composite environment determines both
   offsets. A non-reading stream does not have to initialize past. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import gzlib.
Import ListNotations.
Local Open Scope Z_scope.

Definition ge := Clight.globalenv gzlib.prog.
Definition state_tag : ident :=
  ltac:(let vars := eval cbn [fn_temps f_gzeof] in (fn_temps f_gzeof) in
        lazymatch vars with (_, tptr (Tstruct ?tag _)) :: _ => exact tag end).
Definition position (field: ident) (delta: Z) : Prop :=
  exists co, (genv_cenv ge)!state_tag = Some co /\
             field_offset ge field (co_members co) = Errors.OK (delta, Full).

Lemma fields : position _x 0 /\ position _mode 24 /\ position _past 92.
Proof. repeat split; eexists; split; reflexivity. Qed.

Definition handle := tptr (Tstruct _gzFile_s noattr).
Definition state := Tstruct state_tag noattr.
Lemma dimensions :
  sizeof ge state = 248 /\ alignof ge state = 8 /\ sizeof ge (Tstruct _gzFile_s noattr) = 24.
Proof. repeat split; reflexivity. Qed.

Definition load_int (m: mem) (b: block) (ofs: ptrofs) (delta: Z) (v: int) :=
  Mem.loadv Mint32 m (Vptr b (Ptrofs.add ofs (Ptrofs.repr delta))) = Some (Vint v).

Lemma read_member le m b ofs field delta v
      (st: le!_state = Some (Vptr b ofs))
      (layout: position field delta)
      (loaded: load_int m b ofs delta v) :
  eval_expr ge empty_env le m
    (Efield (Ederef (Etempvar _state (tptr state)) state) field tint) (Vint v).
Proof.
  destruct layout as (co & h & pos).
  eapply eval_Elvalue.
  - eapply eval_Efield_struct.
    + eapply eval_Elvalue.
      * eapply eval_Ederef. apply eval_Etempvar. exact st.
      * apply deref_loc_copy. reflexivity.
    + reflexivity.
    + exact h.
    + exact pos.
  - eapply deref_loc_value; [reflexivity | exact loaded].
Qed.

Lemma not_null m b ofs (valid: Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true) :
  sem_binary_operation ge Oeq (Vptr b ofs) handle (Vlong Int64.zero) (tptr tvoid) m =
  Some (Val.of_bool false).
Proof.
  unfold sem_binary_operation, sem_cmp, cmp_ptr, Val.cmplu_bool.
  simpl. unfold Mem.weak_valid_pointer in valid.
  rewrite valid. reflexivity.
Qed.

Ltac enter :=
  eapply eval_funcall_internal;
  [eapply function_entry2_intro;
   [constructor
   |constructor; [simpl; tauto | constructor]
   |unfold list_disjoint; simpl; intros x y H G; destruct H as [<-|[]];
      repeat match type of G with
      | _ \/ _ => destruct G as [<-|G]; [discriminate|]
      | False => contradiction
      end
   |constructor
   |reflexivity]
  |cbn [f_gzeof fn_body]
  |idtac | idtac].

Ltac variable :=
  eapply eval_Etempvar; repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate);
  reflexivity.

Ltac compare_null answer :=
  eapply exec_Sifthenelse with (v1 := Val.of_bool answer) (b := answer);
  [eapply eval_Ebinop with (v2 := Vlong Int64.zero);
   [variable | eapply eval_Ecast; [apply eval_Econst_int | reflexivity] |]
  |reflexivity|].

Theorem gzeof_null m :
  Clight2.eval_funcall ge m (Internal f_gzeof) [Vlong Int64.zero] E0 m (Vint Int.zero).
Proof.
  enter.
  eapply exec_Sseq_2.
  compare_null true.
  - reflexivity.
  - eapply exec_Sreturn_some. constructor.
  - discriminate.
  - split; [discriminate|reflexivity].
  - reflexivity.
Qed.

Definition reading (mode: int) := Int.eq mode (Int.repr 7247).
Definition writing (mode: int) := Int.eq mode (Int.repr 31153).

Lemma field_equal m (mode k: int):
  sem_binary_operation ge Oeq (Vint mode) tint (Vint k) tint m =
  Some (Val.of_bool (Int.eq mode k)).
Proof. reflexivity. Qed.

Lemma field_unequal m (mode k: int):
  sem_binary_operation ge One (Vint mode) tint (Vint k) tint m =
  Some (Val.of_bool (negb (Int.eq mode k))).
Proof. reflexivity. Qed.

Ltac seq := eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
Ltac fetch b ofs mode :=
  eapply exec_Sset with (v:=Vint mode);
  eapply read_member with (b:=b) (ofs:=ofs) (delta:=24);
  [reflexivity | exact (proj1 (proj2 fields)) | assumption].

(* The only field needed to choose a branch is mode. In particular a
   write-mode stream can have no readable contents at offset 92. *)
Ltac nonnull b ofs :=
  enter;
  [seq; [compare_null false; [apply not_null; assumption | constructor] |];
   seq; [eapply exec_Sset with (v:=Vptr b ofs);
         eapply eval_Ecast; [variable | reflexivity] |]
  |idtac | idtac].

(* The first inequality controls the short-circuit. The second runs
   only when it is true. Save their conjunction in the generated temp. *)
Ltac mode_check b ofs mode answer r :=
  seq; [fetch b ofs mode |];
  eapply exec_Sifthenelse with (v1:=Val.of_bool (negb (reading mode))) (b:=answer);
  [eapply eval_Ebinop; [variable | constructor | apply field_unequal]
  |rewrite r; reflexivity |].

Ltac nonreader b ofs mode r w :=
  seq;
  [mode_check b ofs mode true r;
   seq; [fetch b ofs mode |];
   eapply exec_Sset with (v:=Val.of_bool (negb (writing mode)));
   eapply eval_Ecast with (v1:=Val.of_bool (negb (writing mode)));
   [eapply eval_Ebinop; [variable | constructor | apply field_unequal]
   |rewrite w; reflexivity]
  |eapply exec_Sifthenelse with (b:=negb (writing mode));
   [variable | rewrite w; reflexivity | rewrite w]].

Ltac choose b ofs mode answer r :=
  seq;
  [seq; [fetch b ofs mode |];
   eapply exec_Sifthenelse with (v1:=Val.of_bool (reading mode)) (b:=answer);
   [eapply eval_Ebinop; [variable | constructor | apply field_equal]
   |rewrite r; reflexivity |]
  |idtac].

Theorem gzeof_state (m: mem) b ofs mode past
        (valid: Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true)
        (tag: load_int m b ofs 24 mode)
        (present: reading mode = true -> load_int m b ofs 92 past) :
  Clight2.eval_funcall ge m (Internal f_gzeof) [Vptr b ofs] E0 m
    (Vint (if reading mode then past else Int.zero)).
Proof.
  destruct (reading mode) eqn:r.
  - nonnull b ofs.
    + seq.
      * seq.
        -- mode_check b ofs mode false r. eapply exec_Sset. constructor.
        -- eapply exec_Sifthenelse with (b:=false); [variable | reflexivity | constructor].
      * choose b ofs mode true r.
        -- seq.
           ++ eapply exec_Sset with (v:=Vint past).
              eapply read_member with (b:=b) (ofs:=ofs) (delta:=92).
              ** reflexivity.
              ** exact (proj2 (proj2 fields)).
              ** apply present. reflexivity.
           ++ eapply exec_Sset. eapply eval_Ecast; [variable | reflexivity].
        -- eapply exec_Sreturn_some. variable.
    + split; [discriminate|reflexivity].
    + reflexivity.
  - destruct (writing mode) eqn:w.
    + nonnull b ofs.
      * seq.
        -- nonreader b ofs mode r w. constructor.
        -- choose b ofs mode false r.
           ++ eapply exec_Sset. eapply eval_Ecast; [constructor | reflexivity].
           ++ eapply exec_Sreturn_some. variable.
      * split; [discriminate|reflexivity].
      * reflexivity.
    + nonnull b ofs.
      * eapply exec_Sseq_2.
        -- nonreader b ofs mode r w. eapply exec_Sreturn_some. constructor.
        -- discriminate.
      * split; [discriminate|reflexivity].
      * reflexivity.
Qed.

Print Assumptions gzeof_null.
Print Assumptions gzeof_state.
