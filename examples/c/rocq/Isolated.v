(* Full libuv headers with four unedited definitions and two small
   client files. The private implementation headers are not in this
   translation unit. In particular no declaration of _Atomic was erased. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Zbits AST Values Memory Events Ctypes Cop
  Globalenvs Clight ClightBigstep Clightdefs.
Require Import Accessors Members isolated.
Import ListNotations.
Local Open Scope Z_scope.

Definition g := Clight.globalenv prog.

Lemma first : direct g f_uv_handle_get_loop 8 Mptr payload.
Proof. getter. Qed.
Lemma second : direct g f_uv_now 544 Mint64 wide.
Proof. getter. Qed.
Lemma kind : direct g f_uv_handle_get_type 16 Mint32 word.
Proof. getter. Qed.

(* Identify a concrete function and invoke it via its exported global symbol. *)
Definition bound (name: ident) (f: function) := exists b,
  Genv.find_symbol g name = Some b /\
  Genv.find_funct_ptr g b = Some (Internal f).

Lemma handle_link : bound _uv_handle_get_loop f_uv_handle_get_loop.
Proof. unfold bound. vm_compute. eexists. split; reflexivity. Qed.
Lemma time_link : bound _uv_now f_uv_now.
Proof. unfold bound. vm_compute. eexists. split; reflexivity. Qed.
Lemma type_link : bound _uv_handle_get_type f_uv_handle_get_type.
Proof. unfold bound. vm_compute. eexists. split; reflexivity. Qed.

Ltac begin_call :=
  eapply function_entry2_intro;
  [apply list_norepet_nil | simpl; repeat apply list_norepet_cons; try apply list_norepet_nil; simpl; intuition discriminate
  |unfold list_disjoint; simpl; intros name1 name2 hi hj;
   repeat match goal with | H: _ \/ _ |- _ => destruct H end; try contradiction; subst; discriminate
  |apply alloc_variables_nil |reflexivity].

Ltac invoke resolved target arg result :=
  let addr := fresh "block" in let sym := fresh "symbol" in let fd := fresh "fd" in
  destruct resolved as (addr & sym & fd);
  eapply exec_Scall with (vf:=Vptr addr Ptrofs.zero) (vargs:=[arg])
      (f:=Internal target) (vres:=result);
  [reflexivity
  |eapply eval_Elvalue;
   [eapply eval_Evar_global; [reflexivity | exact sym] |apply deref_loc_reference; reflexivity]
  |eapply eval_Econs; [eapply eval_Etempvar; reflexivity |reflexivity|constructor]
  |rewrite Genv.find_funct_find_funct_ptr; exact fd
  |reflexivity
  |idtac].

Theorem follow m b ofs dest pos ticks
      (next: Mem.loadv Mptr m (address b ofs 8) = Some (Vptr dest pos))
      (time: Mem.loadv Mint64 m (address dest pos 544) = Some (Vlong ticks)) :
  Clight2.eval_funcall g m (Internal f_handle_time) [Vptr b ofs] E0 m (Vlong ticks).
Proof.
  eapply eval_funcall_internal with (m2:=m) (out:=Out_return (Some (Vlong ticks, tulong))).
  - begin_call.
  - eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * invoke handle_link f_uv_handle_get_loop (Vptr b ofs) (Vptr dest pos).
        apply first; [right; eauto|exact next].
      * invoke time_link f_uv_now (Vptr dest pos) (Vlong ticks).
        apply second; [eexists; reflexivity|exact time].
    + eapply exec_Sreturn_some. eapply eval_Etempvar. reflexivity.
  - split; [discriminate|reflexivity].
  - reflexivity.
Qed.

Theorem system_error m b ofs v
      (read: Mem.loadv Mint64 m (address b ofs 88) = Some (Vlong v)) :
  Clight2.eval_funcall g m (Internal f_uv_fs_get_system_error) [Vptr b ofs] E0 m
    (Vint (Int64.loword (Int64.neg v))).
Proof.
  eapply eval_funcall_internal with (m2:=m) (out:=Out_return (Some (Vlong (Int64.neg v), tlong))).
  - begin_call.
  - eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + read_slot b ofs 88 (Vlong v) read.
    + eapply exec_Sreturn_some. eapply eval_Eunop with (v1:=Vlong v).
      * apply eval_Etempvar. reflexivity.
      * reflexivity.
  - split; [discriminate|reflexivity].
  - reflexivity.
Qed.

Lemma low_bits v :
  Int64.loword (Int64.neg v) = Int.repr (- Int64.signed v).
Proof.
  unfold Int64.loword. apply Int.eqm_samerepr.
  apply eqmod_divides with Int64.modulus.
  - rewrite <- (Int64.repr_signed v) at 1. rewrite Int64.neg_repr.
    apply Int64.eqm_sym. apply Int64.eqm_unsigned_repr.
  - exists Int.modulus. reflexivity.
Qed.

(* Clight also returns a value in the case where C negation overflows.
   The first theorem only justifies the machine bits of that evaluation. *)
Lemma overflow :
  Int64.loword (Int64.neg (Int64.repr Int64.min_signed)) = Int.zero /\
  - Int64.min_signed > Int64.max_signed.
Proof. split; [apply Int.same_if_eq; reflexivity | vm_compute; reflexivity]. Qed.

Lemma representable v
      (range: Int.min_signed <= - Int64.signed v <= Int.max_signed) :
  Int.signed (Int64.loword (Int64.neg v)) = - Int64.signed v.
Proof. rewrite low_bits. apply Int.signed_repr. exact range. Qed.

(* In these Clight exports the enum has type tint. Show exactly
   which comparison the actual caller makes after its call. *)
Definition compares (f: function) :=
  forall m b ofs i n, Mem.loadv Mint32 m (address b ofs 16) = Some (Vint i) ->
    Clight2.eval_funcall g m (Internal f) [Vptr b ofs; Vint n] E0 m
      (Val.of_bool (Int.cmp Cgt i n)).

Theorem comparisons : compares f_above /\ compares f_above_as_int.
Proof.
  split; intros m b ofs i n read;
  eapply eval_funcall_internal with (m2:=m)
    (out:=Out_return (Some (Val.of_bool (Int.cmp Cgt i n), tint)));
  [begin_call | | split; [discriminate|destruct (Int.cmp Cgt i n); reflexivity] | reflexivity
  |begin_call | | split; [discriminate|destruct (Int.cmp Cgt i n); reflexivity] | reflexivity].
  all: eapply exec_Sseq_1 with (t1:=E0) (t2:=E0);
    [invoke type_link f_uv_handle_get_type (Vptr b ofs) (Vint i);
     apply kind; [eexists; reflexivity|exact read]
    |eapply exec_Sreturn_some; eapply eval_Ebinop with (v1:=Vint i) (v2:=Vint n);
     [first [apply eval_Etempvar; reflexivity |
             eapply eval_Ecast with (v1:=Vint i); [apply eval_Etempvar; reflexivity|reflexivity]]
     |apply eval_Etempvar; reflexivity
     |reflexivity]].
Qed.

(* The alternative interpretation is expressed by changing just the
   enum type in CompCert's comparison operator. Both words are identical. *)
Theorem different m :
  sem_binary_operation g Ogt (Vint (Int.repr 13)) tint (Vint Int.mone) tint m = Some Vone /\
  sem_binary_operation g Ogt (Vint (Int.repr 13)) tuint (Vint Int.mone) tint m = Some Vzero.
Proof. split; reflexivity. Qed.

Print Assumptions follow.
Print Assumptions system_error.
Print Assumptions low_bits.
Print Assumptions comparisons.
Print Assumptions different.
