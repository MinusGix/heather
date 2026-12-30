(* Actual clightgen output of copy_bytes.c. The two ranges may be
   subranges of one allocation. No destination contents are assumed. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import copy_bytes.
Import ListNotations.
Local Open Scope Z_scope.

Definition body : statement :=
  ltac:(let s := eval cbn [fn_body f_copy_bytes] in (fn_body f_copy_bytes) in
        lazymatch s with Ssequence _ (Sloop ?loop _) => exact loop end).
Definition advance : statement :=
  ltac:(let s := eval cbn [fn_body f_copy_bytes] in (fn_body f_copy_bytes) in
        lazymatch s with Ssequence _ (Sloop _ ?step) => exact step end).

Definition at_offset (ofs: ptrofs) (i: Z) : ptrofs :=
  Ptrofs.add ofs (Ptrofs.mul Ptrofs.one (Ptrofs.of_int64 (Int64.repr i))).

Lemma unsigned_at ofs i (hi: 0 <= i <= Int64.max_unsigned)
    (fits: Ptrofs.unsigned ofs + i < Ptrofs.modulus) :
    Ptrofs.unsigned (at_offset ofs i) = Ptrofs.unsigned ofs + i.
Proof.
  unfold at_offset. rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by lia.
  unfold Ptrofs.add. pose proof (Ptrofs.unsigned_range ofs).
  rewrite (Ptrofs.unsigned_repr i) by (unfold Ptrofs.max_unsigned; lia).
  apply Ptrofs.unsigned_repr. unfold Ptrofs.max_unsigned. lia.
Qed.

Ltac keep := repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate);
             first [eassumption | reflexivity].
Ltac read := eapply eval_Etempvar; keep.

Section Copy.
Variable ge: genv.
Variable before: mem.
Variable n: Z.

Definition initial (to from: val) : temp_env :=
  PTree.set _n (Vlong (Int64.repr n)) (PTree.set _from from
    (PTree.set _to to (create_undef_temps (fn_temps f_copy_bytes)))).

Lemma entry to from :
  function_entry2 ge f_copy_bytes [to; from; Vlong (Int64.repr n)]
    before empty_env (initial to from) before.
Proof.
  eapply function_entry2_intro.
  - constructor.
  - simpl. repeat constructor; simpl; intuition discriminate.
  - unfold list_disjoint. simpl. intros x y H G.
    destruct H as [<-|[<-|[<-|[]]]]; destruct G as [<-|[<-|[]]]; discriminate.
  - constructor.
  - reflexivity.
Qed.

Variable dst src: block.
Variable d s: ptrofs.
Variable bytes: Z -> int.

Definition outside (b: block) (ofs: Z) : Prop :=
  b <> dst \/ ofs < Ptrofs.unsigned d \/ Ptrofs.unsigned d + n <= ofs.
Definition copied (m: mem) (i: Z) : Prop :=
  forall j, 0 <= j < i ->
    Mem.load Mint8unsigned m dst (Ptrofs.unsigned d + j) = Some (Vint (bytes j)).
Definition writable (m: mem) : Prop :=
  forall j, 0 <= j < n ->
    Mem.valid_access m Mint8unsigned dst (Ptrofs.unsigned d + j) Writable.
Definition initialized (m: mem) : Prop :=
  forall j, 0 <= j < n ->
    Mem.load Mint8unsigned m src (Ptrofs.unsigned s + j) = Some (Vint (bytes j)).

Hypothesis size: 0 <= n <= Int64.max_unsigned.
Hypothesis source_fits: Ptrofs.unsigned s + n <= Ptrofs.modulus.
Hypothesis dest_fits: Ptrofs.unsigned d + n <= Ptrofs.modulus.
Hypothesis disjoint: src <> dst \/ Ptrofs.unsigned s + n <= Ptrofs.unsigned d \/
                                 Ptrofs.unsigned d + n <= Ptrofs.unsigned s.
Hypothesis source: initialized before.
Hypothesis dest: writable before.

Lemma source_preserved m (kept: Mem.unchanged_on outside before m) : initialized m.
Proof.
  intros j hj. eapply Mem.load_unchanged_on; [exact kept | |apply source; assumption].
  change (size_chunk Mint8unsigned) with 1. unfold outside.
  destruct disjoint as [other | sides]; [left; assumption |right; lia].
Qed.

Definition memory (m: mem) (i: Z) : Prop :=
  Mem.unchanged_on outside before m /\ writable m /\ copied m i.

Lemma store_byte m i (hi: 0 <= i < n) (inv: memory m i) :
  exists m',
    Mem.storev Mint8unsigned m (Vptr dst (at_offset d i)) (Vint (bytes i)) = Some m' /\
    memory m' (i + 1).
Proof.
  destruct inv as (kept & write & prev).
  destruct (Mem.valid_access_store _ _ _ _ (Vint (bytes i)) (write i hi)) as (m' & put).
  exists m'. split.
  - unfold Mem.storev. rewrite unsigned_at by lia.
    change (size_chunk Mint8unsigned) with 1. rewrite zle_true by lia. exact put.
  - split.
    + eapply Mem.unchanged_on_trans; [exact kept |].
      eapply Mem.store_unchanged_on; [exact put |].
      change (size_chunk Mint8unsigned) with 1. unfold outside.
      intros j hj [diff|sides]; [contradiction|lia].
    + split.
      * intros j hj. eapply Mem.store_valid_access_1; [exact put|apply write; assumption].
      * intros j hj. destruct (Z.eq_dec j i) as [->|earlier].
        -- rewrite (Mem.load_store_same _ _ _ _ _ _ put).
           f_equal. symmetry. exact (Mem.load_cast _ _ _ _ _ (source i hi)).
        -- rewrite (Mem.load_store_other _ _ _ _ _ _ put).
           ++ apply prev; lia.
           ++ change (size_chunk Mint8unsigned) with 1. right. left. lia.
Qed.

Definition frame (le: temp_env) (i: Z) : Prop :=
  le!_to = Some (Vptr dst d) /\ le!_from = Some (Vptr src s) /\
  le!_n = Some (Vlong (Int64.repr n)) /\ le!_i = Some (Vlong (Int64.repr i)).

Lemma iteration m i le (hi: 0 <= i < n) (inv: memory m i) (temps: frame le i) :
  exists m' le1 le2,
    exec_stmt function_entry2 ge empty_env le m body E0 le1 m' Out_normal /\
    exec_stmt function_entry2 ge empty_env le1 m' advance E0 le2 m' Out_normal /\
    memory m' (i + 1) /\ frame le2 (i + 1).
Proof.
  destruct (store_byte m i hi inv) as (m' & put & next).
  destruct temps as (pd & ps & pn & pi).
  assert (get: Mem.loadv Mint8unsigned m (Vptr src (at_offset s i)) = Some (Vint (bytes i))).
  { unfold Mem.loadv. rewrite unsigned_at by lia. change (size_chunk Mint8unsigned) with 1.
    rewrite zle_true by lia. apply source_preserved; [apply inv|assumption]. }
  set (le1 := PTree.set _t'1 (Vint (bytes i)) le).
  exists m', le1, (PTree.set _i (Vlong (Int64.repr (i + 1))) le1).
  unfold le1. split.
  - eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + eapply exec_Sifthenelse with
        (v1 := Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr n))) (b := true).
      * eapply eval_Ebinop; [read | read | reflexivity].
      * unfold Int64.ltu. repeat rewrite Int64.unsigned_repr by lia.
        rewrite zlt_true by lia. reflexivity.
      * constructor.
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * eapply exec_Sset. eapply eval_Elvalue.
        -- eapply eval_Ederef. eapply eval_Ebinop; [read | read | reflexivity].
        -- eapply deref_loc_value; [reflexivity | exact get].
      * eapply exec_Sassign with (v := Vint (bytes i)) (v2 := Vint (bytes i)).
        -- eapply eval_Ederef. eapply eval_Ebinop; [read | read | reflexivity].
        -- read.
        -- change (Some (Val.zero_ext 8 (Vint (bytes i))) = Some (Vint (bytes i))).
           f_equal. symmetry. exact (Mem.load_cast _ _ _ _ _ (source i hi)).
        -- eapply assign_loc_value; [reflexivity | exact put].
  - split.
    + apply exec_Sset. eapply eval_Ebinop; [read | apply eval_Econst_int |].
      change (Some (Vlong (Int64.add (Int64.repr i) (Int64.repr 1))) = Some (Vlong (Int64.repr (i + 1)))).
      rewrite Int64.add_unsigned. rewrite (Int64.unsigned_repr i) by lia. reflexivity.
    + split; [exact next |]. unfold frame. repeat split; keep.
Qed.

Lemma loop (fuel: nat) :
  forall m i le, 0 <= i <= n -> n - i <= Z.of_nat fuel -> memory m i -> frame le i ->
    exists m' le',
      exec_stmt function_entry2 ge empty_env le m (Sloop body advance) E0 le' m' Out_normal /\
      memory m' n.
Proof.
  induction fuel as [fuel IH] using lt_wf_ind. intros m i le hi budget inv temps.
  destruct (Z.eq_dec i n) as [->|more].
  - exists m, le. split; [|exact inv].
    destruct temps as (pd & ps & pn & pi).
    eapply exec_Sloop_stop1 with (out':=Out_break); [|constructor].
    eapply exec_Sseq_2; [|discriminate].
    eapply exec_Sifthenelse with
      (v1 := Val.of_bool (Int64.ltu (Int64.repr n) (Int64.repr n))) (b:=false).
    + eapply eval_Ebinop; [read | read | reflexivity].
    + unfold Int64.ltu. rewrite zlt_false by lia. reflexivity.
    + constructor.
  - destruct (iteration m i le ltac:(lia) inv temps) as (m1 & le1 & le2 & run & step & inv' & temps').
    destruct (IH (Z.to_nat (n - (i + 1))) ltac:(lia) m1 (i + 1) le2
                 ltac:(lia) ltac:(lia) inv' temps') as (m' & le' & rest & done).
    exists m', le'. split; [|assumption].
    eapply exec_Sloop_loop with (t1:=E0) (t2:=E0) (t3:=E0);
      [exact run | constructor | exact step | exact rest].
Qed.

Theorem copy_bytes_frame :
  exists after,
    Clight2.eval_funcall ge before (Internal f_copy_bytes)
      [Vptr dst d; Vptr src s; Vlong (Int64.repr n)] E0 after Vundef /\
    copied after n /\ initialized after /\ writable after /\
    Mem.unchanged_on outside before after.
Proof.
  set (le := initial (Vptr dst d) (Vptr src s)).
  assert (start: frame (PTree.set _i (Vlong (Int64.repr 0)) le) 0).
  { unfold frame, le, initial. repeat split; keep. }
  assert (empty: memory before 0).
  { split; [apply Mem.unchanged_on_refl |]. split; [exact dest|intros j hj; lia]. }
  destruct (loop (Z.to_nat n) before 0 _ ltac:(lia) ltac:(lia) empty start)
    as (after & le' & run & kept & write & bytes').
  exists after. split.
  - eapply eval_funcall_internal with (le1:=le).
    + apply entry.
    + cbn [f_copy_bytes fn_body].
      eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * eapply exec_Sset. eapply eval_Ecast; [apply eval_Econst_int | reflexivity].
      * exact run.
    + reflexivity.
    + reflexivity.
  - split; [exact bytes' |]. split; [apply source_preserved; assumption |].
    split; assumption.
Qed.
End Copy.

(* A zero count reads neither pointer, including when both are null. *)
Theorem copy_bytes_empty ge m to from :
  Clight2.eval_funcall ge m (Internal f_copy_bytes)
    [to; from; Vlong (Int64.repr 0)] E0 m Vundef.
Proof.
  eapply eval_funcall_internal with (le1:=initial 0 to from).
  - apply entry.
  - cbn [f_copy_bytes fn_body].
    eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + eapply exec_Sset. eapply eval_Ecast; [apply eval_Econst_int | reflexivity].
    + eapply exec_Sloop_stop1 with (out':=Out_break); [|constructor].
      eapply exec_Sseq_2; [|discriminate].
      eapply exec_Sifthenelse with
        (v1 := Val.of_bool (Int64.ltu (Int64.repr 0) (Int64.repr 0))) (b:=false).
      * unfold initial. eapply eval_Ebinop; [read | read | reflexivity].
      * reflexivity.
      * constructor.
  - reflexivity.
  - reflexivity.
Qed.

Print Assumptions copy_bytes_frame.
Print Assumptions copy_bytes_empty.
