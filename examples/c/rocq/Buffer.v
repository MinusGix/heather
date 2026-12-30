(* Read and write fields in the same Clight state as gzeof and gztell64.
   The caller need not initialize want before calling gzbuffer. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import gzlib EndOfFile Position.
Import ListNotations.
Local Open Scope Z_scope.

Lemma buffer_fields : position _size 40 /\ position _want 44.
Proof. split; eexists; split; reflexivity. Qed.

Definition wraps (n: int) := Int.ltu (Int.shl n Int.one) n.
Definition at_least_eight (n: int) :=
  if Int.ltu n (Int.repr 8) then Int.repr 8 else n.

Lemma double_check n : wraps n = true <-> 2147483648 <= Int.unsigned n.
Proof.
  pose proof (Int.unsigned_range n) as range.
  unfold wraps, Int.ltu. rewrite Int.shl_mul_two_p. unfold Int.mul.
  change (Int.unsigned (Int.repr (two_p (Int.unsigned Int.one)))) with 2.
  rewrite Int.unsigned_repr_eq.
  change Int.modulus with 4294967296 in *.
  destruct (zlt (Int.unsigned n) 2147483648).
  - rewrite Z.mod_small by lia. rewrite zlt_false by lia. split; [discriminate|lia].
  - rewrite <- (Z.mod_unique (Int.unsigned n * 2) 4294967296 1
             (Int.unsigned n * 2 - 4294967296)) by (first [left; lia | lia]).
    rewrite zlt_true by lia. split; [lia|reflexivity].
Qed.

Lemma requested n : Int.unsigned (at_least_eight n) = Z.max 8 (Int.unsigned n).
Proof.
  unfold at_least_eight, Int.ltu. change (Int.unsigned (Int.repr 8)) with 8.
  destruct (zlt (Int.unsigned n) 8).
  - change (Int.unsigned (Int.repr 8)) with 8. lia.
  - lia.
Qed.


Lemma unsigned_member le m b ofs field delta
      (st: le!_state = Some (Vptr b ofs))
      (layout: position field delta) :
  eval_lvalue ge empty_env le m
    (Efield (Ederef (Etempvar _state (tptr state)) state) field tuint)
    b (Ptrofs.add ofs (Ptrofs.repr delta)) Full.
Proof.
  destruct layout as (co & h & pos).
  eapply eval_Efield_struct.
  - eapply eval_Elvalue.
    + eapply eval_Ederef. apply eval_Etempvar. exact st.
    + apply deref_loc_copy. reflexivity.
  - reflexivity.
  - exact h.
  - exact pos.
Qed.

Ltac buffer_entry :=
  lazymatch goal with
  | |- Clight2.eval_funcall _ _ _ _ _ ?after ?r =>
      eapply eval_funcall_internal with (m2:=after) (out:=Out_return (Some (r, tint)))
  end;
  [eapply function_entry2_intro;
   [apply list_norepet_nil
   |apply list_norepet_cons; [simpl; intuition discriminate | apply list_norepet_cons; [simpl; tauto|apply list_norepet_nil]]
   |unfold list_disjoint; simpl; intros x y H G; destruct H as [<-|[<-|[]]];
    repeat match type of G with
      | _ \/ _ => destruct G as [<-|G]; [discriminate|]
      | False => contradiction
    end
   |constructor
   |reflexivity]
  |cbn [f_gzbuffer fn_body]
  |split; [discriminate|reflexivity] | reflexivity].

Ltac reject :=
  eapply exec_Sreturn_some;
  eapply eval_Eunop; [constructor|reflexivity].

Ltac open_handle b ofs :=
  buffer_entry;
  seq; [compare_null false; [apply not_null; assumption | constructor] |];
  seq; [eapply exec_Sset with (v:=Vptr b ofs);
        eapply eval_Ecast; [variable | reflexivity] |].

Theorem gzbuffer_null m n :
  Clight2.eval_funcall ge m (Internal f_gzbuffer) [Vlong Int64.zero; Vint n] E0 m (Vint Int.mone).
Proof.
  buffer_entry. eapply exec_Sseq_2.
  - compare_null true; [reflexivity|reject].
  - discriminate.
Qed.

Theorem gzbuffer_closed m b ofs n mode
        (valid: Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true)
        (tag: load_int m b ofs 24 mode)
        (closed: active mode = false) :
  Clight2.eval_funcall ge m (Internal f_gzbuffer) [Vptr b ofs; Vint n] E0 m (Vint Int.mone).
Proof.
  unfold active in closed. apply Bool.orb_false_iff in closed as [r w].
  open_handle b ofs.
  eapply exec_Sseq_2.
  - nonreader b ofs mode r w. reject.
  - discriminate.
Qed.


(* Reuse the actual test of mode. After both open paths the state
   pointer and unsigned parameter still have their entry values. *)
Ltac accepted_handle b ofs mode live :=
  let r := fresh "reads" in
  unfold active in live;
  destruct (reading mode) eqn:r;
  [open_handle b ofs;
   seq; [seq; [mode_check b ofs mode false r; eapply exec_Sset; constructor
              |eapply exec_Sifthenelse with (b:=false); [variable | reflexivity | constructor]]|]
  |simpl in live; open_handle b ofs;
   seq; [nonreader b ofs mode r live; constructor |]].

Lemma is_allocated m used :
  sem_binary_operation ge One (Vint used) tuint (Vint (Int.repr 0)) tint m =
  Some (Val.of_bool (negb (Int.eq used Int.zero))).
Proof. reflexivity. Qed.

Ltac allocation_test b ofs used answer e :=
  seq; [eapply exec_Sset with (v:=Vint used);
        eapply eval_Elvalue;
        [eapply unsigned_member with (b:=b) (ofs:=ofs) (delta:=40);
         [reflexivity | exact (proj1 buffer_fields)]
        |eapply deref_loc_value; [reflexivity|assumption]]|];
  eapply exec_Sifthenelse with (v1:=Val.of_bool (negb (Int.eq used Int.zero))) (b:=answer);
  [eapply eval_Ebinop; [variable | constructor | apply is_allocated]
  |rewrite e; reflexivity |].

Lemma doubled m n :
  sem_binary_operation ge Oshl (Vint n) tuint (Vint (Int.repr 1)) tint m =
  Some (Vint (Int.shl n Int.one)).
Proof. reflexivity. Qed.

Lemma too_big m n :
  sem_binary_operation ge Olt (Vint (Int.shl n Int.one)) tuint (Vint n) tuint m =
  Some (Val.of_bool (wraps n)).
Proof. reflexivity. Qed.

Ltac large_test n answer e :=
  eapply exec_Sifthenelse with (v1:=Val.of_bool (wraps n)) (b:=answer);
  [eapply eval_Ebinop with (v1:=Vint (Int.shl n Int.one));
   [eapply eval_Ebinop; [variable | constructor | apply doubled] | variable | apply too_big]
  |rewrite e; reflexivity |].

Theorem gzbuffer_refused m b ofs n mode used
        (valid: Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true)
        (tag: load_int m b ofs 24 mode)
        (live: active mode = true)
        (size: load_int m b ofs 40 used)
        (bad: used <> Int.zero \/ 2147483648 <= Int.unsigned n) :
  Clight2.eval_funcall ge m (Internal f_gzbuffer) [Vptr b ofs; Vint n] E0 m (Vint Int.mone).
Proof.
  pose proof (Int.eq_spec used Int.zero) as equal.
  destruct (Int.eq used Int.zero) eqn:e.
  - assert (big: wraps n = true) by (apply double_check; tauto).
    accepted_handle b ofs mode live.
    all: seq; [allocation_test b ofs used false e; constructor |].
    all: eapply exec_Sseq_2; [large_test n true big; reject | discriminate].
  - accepted_handle b ofs mode live.
    all: eapply exec_Sseq_2; [allocation_test b ofs used true e; reject | discriminate].
Qed.


Definition want (ofs: ptrofs) := Ptrofs.add ofs (Ptrofs.repr 44).
Definition outside_want (b: block) (ofs: ptrofs) (other: block) (i: Z) :=
  other <> b \/ i < Ptrofs.unsigned ofs + 44 \/ Ptrofs.unsigned ofs + 48 <= i.

Lemma field_address ofs delta
      (field: 0 <= delta < 248)
      (fits: Ptrofs.unsigned ofs + 248 <= Ptrofs.modulus) :
  Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr delta)) = Ptrofs.unsigned ofs + delta.
Proof.
  unfold Ptrofs.add. pose proof (Ptrofs.unsigned_range ofs).
  rewrite (Ptrofs.unsigned_repr delta) by (unfold Ptrofs.max_unsigned; lia).
  apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned. lia.
Qed.

Lemma set_want m b ofs value
      (fits: Ptrofs.unsigned ofs + 248 <= Ptrofs.modulus)
      (write: Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs + 44) Writable) :
  exists after,
    Mem.storev Mint32 m (Vptr b (want ofs)) (Vint value) = Some after /\
    load_int after b ofs 44 value /\ Mem.unchanged_on (outside_want b ofs) m after.
Proof.
  destruct (Mem.valid_access_store _ _ _ _ (Vint value) write) as (after & put).
  exists after.
  unfold Mem.storev, want, load_int, Mem.loadv. rewrite field_address by lia.
  change (size_chunk Mint32) with 4. rewrite !zle_true by lia.
  split; [exact put|]. split.
  - rewrite (Mem.load_store_same _ _ _ _ _ _ put). reflexivity.
  - eapply Mem.store_unchanged_on; [exact put|].
    change (size_chunk Mint32) with 4. unfold outside_want.
    intros i h [diff|sides]; [contradiction|lia].
Qed.

Lemma below_eight m n :
  sem_binary_operation ge Olt (Vint n) tuint (Vint (Int.repr 8)) tint m =
  Some (Val.of_bool (Int.ltu n (Int.repr 8))).
Proof. reflexivity. Qed.

Ltac minimum_test n answer test :=
  eapply exec_Sifthenelse with (v1:=Val.of_bool (Int.ltu n (Int.repr 8))) (b:=answer);
  [eapply eval_Ebinop; [variable | constructor | apply below_eight]
  |rewrite test; reflexivity |].

Ltac store_result b ofs value put :=
  seq;
  [eapply exec_Sassign with (v:=Vint value) (v2:=Vint value);
   [eapply unsigned_member with (b:=b) (ofs:=ofs) (delta:=44);
    [reflexivity|exact (proj2 buffer_fields)]
   |variable
   |reflexivity
   |eapply assign_loc_value; [reflexivity|exact put]]
  |eapply exec_Sreturn_some; constructor].

Theorem gzbuffer_success m b ofs n mode
        (valid: Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true)
        (tag: load_int m b ofs 24 mode)
        (live: active mode = true)
        (empty: load_int m b ofs 40 Int.zero)
        (small: Int.unsigned n < 2147483648)
        (fits: Ptrofs.unsigned ofs + 248 <= Ptrofs.modulus)
        (write: Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs + 44) Writable) :
  exists after,
    Clight2.eval_funcall ge m (Internal f_gzbuffer) [Vptr b ofs; Vint n] E0 after (Vint Int.zero) /\
    load_int after b ofs 44 (at_least_eight n) /\
    Mem.unchanged_on (outside_want b ofs) m after.
Proof.
  destruct (set_want m b ofs (at_least_eight n) fits write) as (after & put & frame).
  exists after. split; [|exact frame].
  assert (zero: Int.eq Int.zero Int.zero = true) by reflexivity.
  assert (ok: wraps n = false) by
    (apply Bool.not_true_is_false; rewrite double_check; lia).
  unfold at_least_eight in put. destruct (Int.ltu n (Int.repr 8)) eqn:test.
  - accepted_handle b ofs mode live.
    all: seq; [allocation_test b ofs Int.zero false zero; constructor|].
    all: seq; [large_test n false ok; constructor|].
    all: seq; [minimum_test n true test; eapply exec_Sset; constructor|].
    all: store_result b ofs (Int.repr 8) put.
  - accepted_handle b ofs mode live.
    all: seq; [allocation_test b ofs Int.zero false zero; constructor|].
    all: seq; [large_test n false ok; constructor|].
    all: seq; [minimum_test n false test; constructor|].
    all: store_result b ofs n put.
Qed.


(* The observer calls start in the memory produced by the setter.
   Derive their access premises instead of assuming them again. *)
Section After.
Context {m m': mem} {b: block} {ofs: ptrofs}.
Hypothesis same: Mem.unchanged_on (outside_want b ofs) m m'.

Lemma still_valid :
  Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true ->
  Mem.weak_valid_pointer m' b (Ptrofs.unsigned ofs) = true.
Proof.
  rewrite !Mem.weak_valid_pointer_spec, !Mem.valid_pointer_nonempty_perm.
  intros [p|p]; [left|right]; eapply Mem.perm_unchanged_on; [exact same| |exact p|exact same| |exact p];
    unfold outside_want; right; left; lia.
Qed.

Lemma unchanged_field chunk delta value
      (fits: Ptrofs.unsigned ofs + 248 <= Ptrofs.modulus)
      (field: 0 <= delta < 248)
      (outside: delta + size_chunk chunk <= 44 \/ 48 <= delta) :
  let ptr := Vptr b (Ptrofs.add ofs (Ptrofs.repr delta)) in
  Mem.loadv chunk m ptr = Some value -> Mem.loadv chunk m' ptr = Some value.
Proof.
  cbn zeta. unfold Mem.loadv. rewrite field_address by lia.
  destruct (zle _ _); [|discriminate].
  eapply Mem.load_unchanged_on; [exact same|].
  unfold outside_want. intros. right. lia.
Qed.
End After.

Theorem gzbuffer_observers m b ofs n mode pos past skip
        (valid: Mem.weak_valid_pointer m b (Ptrofs.unsigned ofs) = true)
        (tag: load_int m b ofs 24 mode)
        (live: active mode = true)
        (empty: load_int m b ofs 40 Int.zero)
        (small: Int.unsigned n < 2147483648)
        (fits: Ptrofs.unsigned ofs + 248 <= Ptrofs.modulus)
        (write: Mem.valid_access m Mint32 b (Ptrofs.unsigned ofs + 44) Writable)
        (offset: load_long m b ofs 16 pos)
        (flag: load_int m b ofs 92 past)
        (loaded: Int.eq past Int.zero = true -> load_long m b ofs 112 skip) :
  exists after,
    Clight2.eval_funcall ge m (Internal f_gzbuffer) [Vptr b ofs; Vint n] E0 after (Vint Int.zero) /\
    load_int after b ofs 44 (at_least_eight n) /\
    Mem.unchanged_on (outside_want b ofs) m after /\
    Clight2.eval_funcall ge after (Internal f_gzeof) [Vptr b ofs] E0 after
        (Vint (if reading mode then past else Int.zero)) /\
    Clight2.eval_funcall ge after (Internal f_gztell64) [Vptr b ofs] E0 after
        (Vlong (advance pos past skip)).
Proof.
  destruct (gzbuffer_success m b ofs n mode valid tag live empty small fits write)
    as (after & call & read & frame).
  exists after. split; [exact call|]. split; [exact read|]. split; [exact frame|].
  pose proof (still_valid frame valid) as handle_ok.
  assert (mode_ok: load_int after b ofs 24 mode).
  { apply (unchanged_field frame Mint32 24 (Vint mode) fits); [lia|left; simpl; lia|exact tag]. }
  assert (past_ok: load_int after b ofs 92 past).
  { apply (unchanged_field frame Mint32 92 (Vint past) fits); [lia|right; lia|exact flag]. }
  split.
  - apply gzeof_state; auto.
  - eapply gztell64_active; [exact handle_ok | exact mode_ok | exact live | | exact past_ok |].
    + apply (unchanged_field frame Mint64 16 (Vlong pos) fits); [lia|left; simpl; lia|exact offset].
    + intro e. apply (unchanged_field frame Mint64 112 (Vlong skip) fits);
        [lia|right; lia|apply loaded; exact e].
Qed.

Print Assumptions double_check.
Print Assumptions requested.
Print Assumptions gzbuffer_null.
Print Assumptions gzbuffer_closed.
Print Assumptions gzbuffer_refused.
Print Assumptions gzbuffer_success.
Print Assumptions gzbuffer_observers.
