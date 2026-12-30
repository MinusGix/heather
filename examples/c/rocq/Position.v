(* The same composite environment, a nested field and a signed addition.
   Clight permits the machine sum even if it overflows. State the additional
   premise needed for an ISO C arithmetic result separately. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import gzlib EndOfFile.
Import ListNotations.
Local Open Scope Z_scope.

Definition load_long (m: mem) (b: block) (ofs: ptrofs) (delta: Z) (v: int64) :=
  Mem.loadv Mint64 m (Vptr b (Ptrofs.add ofs (Ptrofs.repr delta))) = Some (Vlong v).

Lemma more_fields :
  position _skip 112 /\
  exists co, (genv_cenv ge)!_gzFile_s = Some co /\
             field_offset ge _pos (co_members co) = Errors.OK (16, Full).
Proof. split; eexists; split; reflexivity. Qed.

Lemma read_skip le m b ofs v
      (st: le!_state = Some (Vptr b ofs))
      (loaded: load_long m b ofs 112 v) :
  eval_expr ge empty_env le m
    (Efield (Ederef (Etempvar _state (tptr state)) state) _skip tlong) (Vlong v).
Proof.
  destruct (proj1 more_fields) as (co & h & off).
  eapply eval_Elvalue.
  - eapply eval_Efield_struct.
    + eapply eval_Elvalue.
      * eapply eval_Ederef. apply eval_Etempvar. exact st.
      * apply deref_loc_copy. reflexivity.
    + reflexivity.
    + exact h.
    + exact off.
  - eapply deref_loc_value; [reflexivity | exact loaded].
Qed.

Lemma read_position le m b ofs v
      (st: le!_state = Some (Vptr b ofs))
      (loaded: load_long m b ofs 16 v) :
  eval_expr ge empty_env le m
    (Efield (Efield (Ederef (Etempvar _state (tptr state)) state) _x
              (Tstruct _gzFile_s noattr)) _pos tlong) (Vlong v).
Proof.
  destruct (proj1 fields) as (c & s & x).
  destruct (proj2 more_fields) as (co & h & off).
  eapply eval_Elvalue.
  - eapply eval_Efield_struct.
    + eapply eval_Elvalue.
      * eapply eval_Efield_struct.
        -- eapply eval_Elvalue.
           ++ eapply eval_Ederef. apply eval_Etempvar. exact st.
           ++ apply deref_loc_copy. reflexivity.
        -- reflexivity.
        -- exact s.
        -- exact x.
      * apply deref_loc_copy. reflexivity.
    + reflexivity.
    + exact h.
    + exact off.
  - eapply deref_loc_value; [reflexivity |].
    change (Ptrofs.repr 0) with Ptrofs.zero. rewrite Ptrofs.add_zero.
    exact loaded.
Qed.

Ltac fail_position :=
  eapply exec_Sreturn_some with (v:=Vint Int.mone);
  eapply eval_Eunop; [apply eval_Econst_int | reflexivity].

Theorem gztell64_null m :
  Clight2.eval_funcall ge m (Internal f_gztell64) [Vlong Int64.zero] E0 m (Vlong Int64.mone).
Proof.
  enter.
  eapply exec_Sseq_2.
  compare_null true.
  - reflexivity.
  - fail_position.
  - discriminate.
  - split; [discriminate|reflexivity].
  - reflexivity.
Qed.

Definition active (mode: int) := orb (reading mode) (writing mode).
Definition advance (pos: int64) (past: int) (skip: int64) :=
  Int64.add pos (if Int.eq past Int.zero then skip else Int64.zero).

Lemma signed_sum m pos skip :
  sem_binary_operation ge Oadd (Vlong pos) tlong (Vlong skip) tlong m =
  Some (Vlong (Int64.add pos skip)).
Proof. reflexivity. Qed.

Lemma exact_sum pos skip
      (fits: Int64.min_signed <= Int64.signed pos + Int64.signed skip <= Int64.max_signed) :
  Int64.signed (Int64.add pos skip) = Int64.signed pos + Int64.signed skip.
Proof. rewrite Int64.add_signed. now apply Int64.signed_repr. Qed.

(* A reduction in the semantics, never a native test with undefined behavior. *)
Example beyond_maximum m :
  sem_binary_operation ge Oadd (Vlong (Int64.repr Int64.max_signed)) tlong
    (Vlong Int64.one) tlong m = Some (Vlong (Int64.repr Int64.min_signed)).
Proof. rewrite signed_sum. f_equal. f_equal. apply Int64.same_if_eq. reflexivity. Qed.

Ltac read_past b ofs past :=
  eapply exec_Sset with (v:=Vint past);
  eapply read_member with (b:=b) (ofs:=ofs) (delta:=92);
  [reflexivity | exact (proj2 (proj2 fields)) | assumption].

Ltac finish_position b ofs pos k :=
  seq;
  [eapply exec_Sset with (v:=Vlong pos);
   eapply read_position with (b:=b) (ofs:=ofs); [reflexivity | assumption]
  |eapply exec_Sreturn_some with (v:=Vlong (Int64.add pos k));
   eapply eval_Ebinop; [variable | variable | apply signed_sum]].

Ltac observe b ofs pos past skip loaded e :=
  lazymatch type of e with
  | _ = true => seq;
   [seq; [read_past b ofs past |];
    eapply exec_Sifthenelse with (b:=false);
    [variable | change (Some (negb (Int.eq past Int.zero)) = Some false);
                rewrite e; reflexivity
    |seq;
     [eapply exec_Sset with (v:=Vlong skip);
      eapply read_skip with (b:=b) (ofs:=ofs); [reflexivity | apply loaded; reflexivity]
     |eapply exec_Sset; eapply eval_Ecast; [variable | reflexivity]]]
   |finish_position b ofs pos skip]
  | _ = false => seq;
   [seq; [read_past b ofs past |];
    eapply exec_Sifthenelse with (b:=true);
    [variable | change (Some (negb (Int.eq past Int.zero)) = Some true);
                rewrite e; reflexivity
    |eapply exec_Sset; eapply eval_Ecast; [apply eval_Econst_int | reflexivity]]
   |finish_position b ofs pos Int64.zero]
  end.

Theorem gztell64_active (m: mem) b ofs mode pos past skip
        (valid: Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true)
        (tag: load_int m b ofs 24 mode)
        (open_mode: active mode = true)
        (offset: load_long m b ofs 16 pos)
        (flag: load_int m b ofs 92 past)
        (loaded: Int.eq past Int.zero = true -> load_long m b ofs 112 skip) :
  Clight2.eval_funcall ge m (Internal f_gztell64) [Vptr b ofs] E0 m
    (Vlong (advance pos past skip)).
Proof.
  unfold active in open_mode.
  (* Split before opening the call. The branches have different final
     temporary environments, although they leave memory unchanged. *)
  unfold advance. destruct (reading mode) eqn:r.
  - destruct (Int.eq past Int.zero) eqn:e; (
      nonnull b ofs;
      [seq;
       [seq;
        [mode_check b ofs mode false r; eapply exec_Sset; constructor
        |eapply exec_Sifthenelse with (b:=false); [variable | reflexivity | constructor]]
       |observe b ofs pos past skip loaded e]
      |split; [discriminate|reflexivity]
      |reflexivity]).
  - simpl in open_mode.
    destruct (Int.eq past Int.zero) eqn:e; (
      nonnull b ofs;
      [seq; [nonreader b ofs mode r open_mode; constructor | observe b ofs pos past skip loaded e]
      |split; [discriminate|reflexivity]
      |reflexivity]).
Qed.

Theorem gztell64_closed (m: mem) b ofs mode
        (valid: Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true)
        (tag: load_int m b ofs 24 mode)
        (closed: active mode = false) :
  Clight2.eval_funcall ge m (Internal f_gztell64) [Vptr b ofs] E0 m (Vlong Int64.mone).
Proof.
  unfold active in closed. apply Bool.orb_false_iff in closed as [r w].
  nonnull b ofs.
  - eapply exec_Sseq_2.
    + nonreader b ofs mode r w. fail_position.
    + discriminate.
  - split; [discriminate|reflexivity].
  - reflexivity.
Qed.

Print Assumptions gztell64_null.
Print Assumptions gztell64_active.
Print Assumptions gztell64_closed.
Print Assumptions exact_sum.
Print Assumptions beyond_maximum.
