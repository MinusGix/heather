(* Against the untouched output of clightgen -normalize on find_byte.c.
   The array is a readable range in one CompCert memory block. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import find_byte.
Import ListNotations.
Local Open Scope Z_scope.

(* Select subtrees from the actual function. A different shape fails here. *)
Definition loop_body : statement :=
  ltac:(let s := eval cbn [fn_body f_find_byte] in (fn_body f_find_byte) in
        lazymatch s with Ssequence _ (Ssequence (Sloop ?body Sskip) _) => exact body end).
Definition guard : statement :=
  ltac:(let s := eval unfold loop_body in loop_body in
        lazymatch s with Ssequence (Ssequence ?read _) _ => exact read end).

Section Find.
Variable ge: genv.
Variable m: mem.
Variable p: val.
Variable n: Z.
Variable c: int.
Variable bytes: Z -> int.

Definition readable : Prop :=
  (n = 0 /\ p = Vnullptr) \/
  exists b ofs, p = Vptr b ofs /\ Ptrofs.unsigned ofs + n <= Ptrofs.modulus /\
    forall i, 0 <= i < n ->
      Mem.load Mint8unsigned m b (Ptrofs.unsigned ofs + i) = Some (Vint (bytes i)).

Hypothesis size: 0 <= n <= Int64.max_unsigned.
Hypothesis view: readable.

Definition frame (le: temp_env) (i: Z) : Prop :=
  le!_xs = Some p /\ le!_n = Some (Vlong (Int64.repr n)) /\
  le!_c = Some (Vint c) /\ le!_i = Some (Vlong (Int64.repr i)).

Definition again (i: Z) : bool := if zlt i n then negb (Int.eq (bytes i) c) else false.

Lemma load_at (i: Z) (hi: 0 <= i < n) :
  exists b ofs, p = Vptr b ofs /\
  Mem.loadv Mint8unsigned m
    (Vptr b (Ptrofs.add ofs (Ptrofs.mul Ptrofs.one (Ptrofs.of_int64 (Int64.repr i))))) =
    Some (Vint (bytes i)).
Proof.
  destruct view as [[Hz _] | (b & ofs & hp & limit & loads)]; [lia |].
  exists b, ofs. split; [assumption |].
  rewrite Ptrofs.mul_commut, Ptrofs.mul_one.
  unfold Ptrofs.of_int64. rewrite Int64.unsigned_repr by lia.
  unfold Mem.loadv, Ptrofs.add.
  pose proof (Ptrofs.unsigned_range ofs).
  rewrite (Ptrofs.unsigned_repr i) by (unfold Ptrofs.max_unsigned; lia).
  rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia).
  change (size_chunk Mint8unsigned) with 1. rewrite zle_true by lia.
  apply loads. assumption.
Qed.

Ltac keep := repeat (rewrite PTree.gss || rewrite PTree.gso by discriminate);
             first [eassumption | reflexivity].
Ltac read := eapply eval_Etempvar; keep.

Lemma guard_exec le i (hi: 0 <= i <= n) (inv: frame le i) :
  exists le',
    exec_stmt function_entry2 ge empty_env le m guard E0 le' m Out_normal /\
    frame le' i /\ le'!_t'1 = Some (Val.of_bool (again i)).
Proof.
  destruct inv as (px & pn & pc & pi).
  assert (test : Int64.ltu (Int64.repr i) (Int64.repr n) =
                 if zlt i n then true else false).
  { unfold Int64.ltu. repeat rewrite Int64.unsigned_repr by lia. reflexivity. }
  unfold again. destruct (zlt i n).
  - destruct (load_at i ltac:(lia)) as (b & ofs & hp & load).
    rewrite hp in px.
    eexists. split.
    + eapply exec_Sifthenelse with
        (v1 := Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr n))) (b := true).
      * eapply eval_Ebinop; [read | read | reflexivity].
      * rewrite test. reflexivity.
      * eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
        -- eapply exec_Sset. eapply eval_Elvalue.
           ++ eapply eval_Ederef. eapply eval_Ebinop; [read | read | reflexivity].
           ++ eapply deref_loc_value; [reflexivity | exact load].
        -- eapply exec_Sset with (v := Val.of_bool (negb (Int.eq (bytes i) c))).
           eapply eval_Ecast with (v1 := Val.of_bool (negb (Int.eq (bytes i) c))).
           ++ eapply eval_Ebinop; [read | read | reflexivity].
           ++ destruct (Int.eq (bytes i) c); reflexivity.
    + split.
      * unfold frame. rewrite hp. repeat split; keep.
      * apply PTree.gss.
  - eexists. split.
    + eapply exec_Sifthenelse with
        (v1 := Val.of_bool (Int64.ltu (Int64.repr i) (Int64.repr n))) (b := false).
      * eapply eval_Ebinop; [read | read | reflexivity].
      * rewrite test. reflexivity.
      * eapply exec_Sset. apply eval_Econst_int.
    + unfold frame. repeat split; keep.
Qed.

Lemma iteration le i (hi: 0 <= i <= n) (inv: frame le i) :
  exists le',
    exec_stmt function_entry2 ge empty_env le m loop_body E0 le' m
      (if again i then Out_normal else Out_break) /\
    frame le' (if again i then i + 1 else i).
Proof.
  destruct (guard_exec le i hi inv) as (test & run & kept & bit).
  destruct (again i).
  - exists (PTree.set _i (Vlong (Int64.repr (i + 1))) test).
    destruct kept as (px & pn & pc & pi). split.
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * eapply exec_Sseq_1 with (t1:=E0) (t2:=E0); [exact run |].
        eapply exec_Sifthenelse with (b:=true); [read | reflexivity | constructor].
      * apply exec_Sset. eapply eval_Ebinop; [read | apply eval_Econst_int |].
        change (Some (Vlong (Int64.add (Int64.repr i) (Int64.repr 1))) = Some (Vlong (Int64.repr (i + 1)))).
        rewrite Int64.add_unsigned. rewrite (Int64.unsigned_repr i) by lia. reflexivity.
    + unfold frame. repeat split; keep.
  - exists test. split; [|exact kept].
    eapply exec_Sseq_2; [|discriminate].
    eapply exec_Sseq_1 with (t1:=E0) (t2:=E0); [exact run |].
    eapply exec_Sifthenelse with (b:=false); [read | reflexivity | constructor].
Qed.

Definition first_from (i j: Z) : Prop :=
  i <= j <= n /\ (j < n -> bytes j = c) /\
  forall k, i <= k < j -> bytes k <> c.

Lemma scan (fuel: nat) :
  forall (i: Z) le, 0 <= i <= n -> n - i <= Z.of_nat fuel -> frame le i ->
  exists j le',
    first_from i j /\
    exec_stmt function_entry2 ge empty_env le m (Sloop loop_body Sskip) E0 le' m Out_normal /\
    frame le' j.
Proof.
  induction fuel as [fuel IH] using lt_wf_ind. intros i le hi budget inv.
  destruct (iteration le i hi inv) as (next & pass & frame').
  destruct (again i) eqn:more.
  - unfold again in more. destruct (zlt i n); [|discriminate].
    assert (neq: bytes i <> c) by (intro e; rewrite e, Int.eq_true in more; discriminate).
    destruct (IH (Z.to_nat (n - (i + 1))) ltac:(lia) (i + 1) next
                 ltac:(lia) ltac:(lia) frame') as (j & final & found & rest & done).
    exists j, final. split.
    + destruct found as (bounds & hit & earlier).
      split; [lia|]. split; [assumption|]. intros k hk.
      destruct (Z.eq_dec k i) as [-> | diff]; [assumption | apply earlier; lia].
    + split; [|assumption].
      eapply exec_Sloop_loop with (t1:=E0) (t2:=E0) (t3:=E0);
        [exact pass | constructor | constructor | exact rest].
  - exists i, next. split.
    + split; [lia|]. split; [|intros; lia]. intros lt.
      unfold again in more. rewrite zlt_true in more by assumption.
      pose proof (Int.eq_spec (bytes i) c).
      destruct (Int.eq (bytes i) c); [assumption | discriminate].
    + split; [|assumption]. eapply exec_Sloop_stop1; [exact pass | constructor].
Qed.

Definition initial : temp_env :=
  PTree.set _c (Vint c) (PTree.set _n (Vlong (Int64.repr n))
    (PTree.set _xs p (create_undef_temps (fn_temps f_find_byte)))).

Theorem find_byte_first :
  exists j, first_from 0 j /\
    Clight2.eval_funcall ge m (Internal f_find_byte)
      [p; Vlong (Int64.repr n); Vint c] E0 m (Vlong (Int64.repr j)).
Proof.
  assert (start: frame (PTree.set _i (Vlong (Int64.repr 0)) initial) 0).
  { unfold frame, initial. repeat split; keep. }
  destruct (scan (Z.to_nat n) 0 _ ltac:(lia) ltac:(lia) start)
    as (j & final & found & run & _ & _ & _ & ret).
  exists j. split; [assumption|].
  eapply eval_funcall_internal with (le1 := initial).
  - eapply function_entry2_intro.
    + constructor.
    + simpl. repeat constructor; simpl; intuition discriminate.
    + unfold list_disjoint. simpl. intros x y H G.
      destruct H as [<-|[<-|[<-|[]]]]; destruct G as [<-|[<-|[<-|[]]]]; discriminate.
    + constructor.
    + reflexivity.
  - cbn [f_find_byte fn_body].
    eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + eapply exec_Sset. eapply eval_Ecast; [apply eval_Econst_int | reflexivity].
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0); [exact run |].
      eapply exec_Sreturn_some. read.
  - split; [discriminate | reflexivity].
  - reflexivity.
Qed.
End Find.

Print Assumptions find_byte_first.
