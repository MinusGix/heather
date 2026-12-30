(* Three pairs in libuv 1.52.1. Any Vptr is carried as a block and
   offset, regardless of whether its pointee is available for a read.
   ISO lifetime conditions on the value are separate from this Clight result. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import access.
Import ListNotations.
Local Open Scope Z_scope.

Definition ge := Clight.globalenv access.prog.
Definition data_at_zero (tag: ident) : Prop :=
  exists co, (genv_cenv ge)!tag = Some co /\
             field_offset ge _data (co_members co) = Errors.OK (0, Full).

(* Compute only the test, not a proof term for the entire composite. *)
Definition initial_field tag :=
  match (genv_cenv ge)!tag with
  | Some co =>
      match field_offset ge _data (co_members co) with
      | Errors.OK (0, Full) => true
      | _ => false
      end
  | None => false
  end.

Lemma initial_field_sound tag : initial_field tag = true -> data_at_zero tag.
Proof.
  unfold initial_field, data_at_zero.
  destruct ((genv_cenv ge)!tag) as [co|]; [|discriminate].
  destruct (field_offset ge _data (co_members co)) as [[delta bf]|] eqn:pos; [|discriminate].
  destruct delta, bf; try discriminate. intro. exists co. split; [reflexivity|exact pos].
Qed.

Lemma data_offsets : data_at_zero _uv_handle_s /\ data_at_zero _uv_req_s /\ data_at_zero _uv_loop_s.
Proof. repeat split; apply initial_field_sound; vm_compute; reflexivity. Qed.

Definition dimensions tag :=
  let ty := Tstruct tag noattr in (sizeof ge ty, alignof ge ty).

Lemma linux_sizes :
  dimensions _uv_handle_s = (96, 8) /\
  dimensions _uv_req_s = (64, 8) /\
  dimensions _uv_loop_s = (848, 8).
Proof. vm_compute. repeat split. Qed.

Definition payload (v: val) := v = Vnullptr \/ exists b ofs, v = Vptr b ofs.

Lemma cast_pointer m v (ok: payload v) : sem_cast v (tptr tvoid) (tptr tvoid) m = Some v.
Proof. destruct ok as [->|(b & ofs & ->)]; reflexivity. Qed.

Definition outside (b: block) (ofs: ptrofs) (other: block) (i: Z) :=
  other <> b \/ i < Ptrofs.unsigned ofs \/ Ptrofs.unsigned ofs + 8 <= i.

Definition fetch (get: function) m b ofs v :=
  Clight2.eval_funcall ge m (Internal get) [Vptr b ofs] E0 m v.

Definition pair (get put: function) :=
  (forall m b ofs v, payload v ->
     Mem.loadv Mptr m (Vptr b ofs) = Some v -> fetch get m b ofs v) /\
  (forall m b ofs v, payload v ->
     Ptrofs.unsigned ofs + 8 <= Ptrofs.modulus ->
     Mem.valid_access m Mptr b (Ptrofs.unsigned ofs) Writable ->
     exists after,
       Clight2.eval_funcall ge m (Internal put) [Vptr b ofs; v] E0 after Vundef /\
       Mem.unchanged_on (outside b ofs) m after /\ fetch get after b ofs v).

Lemma field le m b ofs name tag
      (arg: le!name = Some (Vptr b ofs)) (layout: data_at_zero tag) :
  let ty := Tstruct tag noattr in
  eval_lvalue ge empty_env le m
    (Efield (Ederef (Etempvar name (tptr ty)) ty) _data (tptr tvoid))
    b ofs Full.
Proof.
  destruct layout as (co & h & pos). intro ty.
  replace ofs with (Ptrofs.add ofs (Ptrofs.repr 0)) by apply Ptrofs.add_zero.
  eapply eval_Efield_struct.
  - eapply eval_Elvalue.
    + eapply eval_Ederef. apply eval_Etempvar. exact arg.
    + apply deref_loc_copy. reflexivity.
  - reflexivity.
  - exact h.
  - exact pos.
Qed.

Lemma stored m b ofs v (value: payload v)
      (fits: Ptrofs.unsigned ofs + 8 <= Ptrofs.modulus)
      (write: Mem.valid_access m Mptr b (Ptrofs.unsigned ofs) Writable) :
  exists after,
    Mem.storev Mptr m (Vptr b ofs) v = Some after /\
    Mem.unchanged_on (outside b ofs) m after /\
    Mem.loadv Mptr after (Vptr b ofs) = Some v.
Proof.
  destruct (Mem.valid_access_store _ _ _ _ v write) as (after & st).
  exists after. unfold Mem.storev, Mem.loadv.
  change (size_chunk Mptr) with 8. rewrite !zle_true by lia.
  split; [exact st|]. split.
  - eapply Mem.store_unchanged_on; [exact st|].
    change (size_chunk Mptr) with 8. unfold outside.
    intros i h [diff|sides]; [contradiction|lia].
  - rewrite (Mem.load_store_same _ _ _ _ _ _ st).
    destruct value as [->|(other & offset & ->)]; reflexivity.
Qed.

Ltac entry :=
  eapply function_entry2_intro;
    [apply list_norepet_nil
    |repeat apply list_norepet_cons; try apply list_norepet_nil; simpl; intuition discriminate
    |unfold list_disjoint; simpl; intros x y H G;
      [solve [contradiction | destruct H as [<-|[]]; destruct G as [<-|[]]; discriminate]]
    |apply alloc_variables_nil
    |reflexivity].

Ltac check_pair record_tag offset :=
  let h := fresh "layout" in
  let reader := fresh "reader" in
  pose proof offset as h;
  unfold pair; match goal with
  | |- ?a /\ ?b => assert (reader: a)
  end;
  [intros m b ofs v value load; unfold fetch;
   eapply eval_funcall_internal with (m2:=m) (out:=Out_return (Some (v, tptr tvoid)));
   [entry
   |eapply exec_Sseq_1 with (t1:=E0) (t2:=E0);
    [eapply exec_Sset with (v:=v); eapply eval_Elvalue;
     [eapply field with (tag:=record_tag) (ofs:=ofs) (b:=b); [reflexivity|exact h]
     |eapply deref_loc_value; [reflexivity|exact load]]
    |eapply exec_Sreturn_some; eapply eval_Etempvar; reflexivity]
   |split; [discriminate|apply cast_pointer; exact value]
   |reflexivity]
  |split; [exact reader|]; intros m b ofs v value fits write;
   destruct (stored m b ofs v value fits write) as (after & put & frame & load);
   exists after; split;
   [eapply eval_funcall_internal with (m2:=after) (out:=Out_normal);
    [entry
    |eapply exec_Sassign with (v:=v) (v2:=v);
     [eapply field with (tag:=record_tag) (ofs:=ofs) (b:=b); [reflexivity|exact h]
     |eapply eval_Etempvar; reflexivity
     |apply cast_pointer; exact value
     |eapply assign_loc_value; [reflexivity|exact put]]
    |reflexivity
    |reflexivity]
   |split; [exact frame|exact (reader after b ofs v value load)]]].

Theorem handle_data : pair f_uv_handle_get_data f_uv_handle_set_data.
Proof. check_pair _uv_handle_s (proj1 data_offsets). Qed.

Theorem request_data : pair f_uv_req_get_data f_uv_req_set_data.
Proof. check_pair _uv_req_s (proj1 (proj2 data_offsets)). Qed.

Theorem loop_data : pair f_uv_loop_get_data f_uv_loop_set_data.
Proof. check_pair _uv_loop_s (proj2 (proj2 data_offsets)). Qed.

Print Assumptions handle_data.
Print Assumptions request_data.
Print Assumptions loop_data.
Print Assumptions linux_sizes.
