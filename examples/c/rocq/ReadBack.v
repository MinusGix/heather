(* A caller uses the contents of the destination immediately after a
   write. Preserve the rest of the caller's memory across both calls. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Globalenvs Clight ClightBigstep Clightdefs.
Require Import copy_find Linked.
Require Copy Search copy_bytes find_byte.
Import ListNotations.
Local Open Scope Z_scope.

Definition pointer (p: val) : Prop := p = Vnullptr \/ exists b o, p = Vptr b o.

Lemma cast_pointer m p (ok: pointer p) :
  sem_cast p (tptr tuchar) (tptr tuchar) m = Some p.
Proof. destruct ok as [->|(b & o & ->)]; reflexivity. Qed.

Ltac read := eapply eval_Etempvar; reflexivity.

(* This part depends only on how the two exported functions behave
   in this call, and that the second one starts where the first left off. *)
Lemma use_results (p: Clight.program) (before after: mem)
    (to from: val) (n answer: int64) (c: int)
    (dest: pointer to) (source: pointer from) (small: Int.zero_ext 8 c = c)
    (copy search: Clight.fundef)
    (copy_symbol: lookup p _copy_bytes = Some copy)
    (search_symbol: lookup p _find_byte = Some search)
    (copy_type: type_of_fundef copy =
       Tfunction [tptr tuchar; tptr tuchar; tulong] tvoid cc_default)
    (search_type: type_of_fundef search =
       Tfunction [tptr tuchar; tulong; tuchar] tulong cc_default)
    (write: Clight2.eval_funcall (globalenv p) before copy
       [to; from; Vlong n] E0 after Vundef)
    (scan: Clight2.eval_funcall (globalenv p) after search
       [to; Vlong n; Vint c] E0 after (Vlong answer)) :
  Clight2.eval_funcall (globalenv p) before (Internal f_copy_find)
    [to; from; Vlong n; Vint c] E0 after (Vlong answer).
Proof.
  destruct (address p _ _ copy_symbol) as (a & ca & fa).
  destruct (address p _ _ search_symbol) as (b & cb & fb).
  eapply eval_funcall_internal.
  - eapply function_entry2_intro.
    + constructor.
    + simpl. repeat constructor; simpl; intuition discriminate.
    + unfold list_disjoint. simpl. intros i j hi hj.
      destruct hi as [<-|[<-|[<-|[<-|[]]]]]; destruct hj as [<-|[]]; discriminate.
    + constructor.
    + reflexivity.
  - cbn [f_copy_find fn_body].
    eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
    + eapply exec_Scall with (tyargs:=[tptr tuchar; tptr tuchar; tulong])
        (tyres:=tvoid) (cconv:=cc_default) (vf:=Vptr a Ptrofs.zero)
        (vargs:=[to; from; Vlong n]) (f:=copy) (vres:=Vundef).
      * reflexivity.
      * eapply eval_Elvalue.
        -- eapply eval_Evar_global; [reflexivity|exact ca].
        -- apply deref_loc_reference. reflexivity.
      * eapply eval_Econs; [read|apply cast_pointer; exact dest|].
        eapply eval_Econs; [read|apply cast_pointer; exact source|].
        eapply eval_Econs; [read|reflexivity|constructor].
      * rewrite Genv.find_funct_find_funct_ptr. exact fa.
      * exact copy_type.
      * exact write.
    + eapply exec_Sseq_1 with (t1:=E0) (t2:=E0).
      * eapply exec_Scall with (tyargs:=[tptr tuchar; tulong; tuchar])
          (tyres:=tulong) (cconv:=cc_default) (vf:=Vptr b Ptrofs.zero)
          (vargs:=[to; Vlong n; Vint c]) (f:=search) (vres:=Vlong answer).
        -- reflexivity.
        -- eapply eval_Elvalue.
           ++ eapply eval_Evar_global; [reflexivity|exact cb].
           ++ apply deref_loc_reference. reflexivity.
        -- eapply eval_Econs; [read|apply cast_pointer; exact dest|].
           eapply eval_Econs; [read|reflexivity|].
           eapply eval_Econs; [read| |constructor].
           change (Some (Vint (Int.zero_ext 8 c)) = Some (Vint c)).
           now rewrite small.
        -- rewrite Genv.find_funct_find_funct_ptr. exact fb.
        -- exact search_type.
        -- exact scan.
      * eapply exec_Sreturn_some. read.
  - split; [discriminate|reflexivity].
  - reflexivity.
Qed.

Theorem copy_then_search (p: Clight.program) (built: linked p)
    (before: mem) (n: Z) (dst src: block) (d s: ptrofs)
    (c: int) (bytes: Z -> int)
    (small: Int.zero_ext 8 c = c)
    (size: 0 <= n <= Int64.max_unsigned)
    (source_fits: Ptrofs.unsigned s + n <= Ptrofs.modulus)
    (dest_fits: Ptrofs.unsigned d + n <= Ptrofs.modulus)
    (apart: src <> dst \/ Ptrofs.unsigned s + n <= Ptrofs.unsigned d \/
                           Ptrofs.unsigned d + n <= Ptrofs.unsigned s)
    (source: Copy.initialized n src s bytes before)
    (dest: Copy.writable n dst d before) :
  exists after j,
    Clight2.eval_funcall (globalenv p) before (Internal f_copy_find)
      [Vptr dst d; Vptr src s; Vlong (Int64.repr n); Vint c] E0 after
      (Vlong (Int64.repr j)) /\
    Search.first_from n c bytes 0 j /\
    Copy.copied dst d bytes after n /\
    Copy.initialized n src s bytes after /\
    Copy.writable n dst d after /\
    Mem.unchanged_on (Copy.outside n dst d) before after.
Proof.
  destruct built as [_ [_ [copy search]]].
  destruct (Copy.copy_bytes_frame (globalenv p) before n dst src d s bytes
     size source_fits dest_fits apart source dest)
    as (after & write & now_readable & kept).
  assert (view: Search.readable after (Vptr dst d) n bytes).
  { right. exists dst, d. split; [reflexivity|]. exact (conj dest_fits now_readable). }
  destruct (Search.find_byte_first (globalenv p) after (Vptr dst d) n c bytes size view)
    as (j & hit & scan).
  exists after, j. split.
  - eapply use_results with (copy:=Internal copy_bytes.f_copy_bytes)
                            (search:=Internal find_byte.f_find_byte).
    + right. now exists dst, d.
    + right. now exists src, s.
    + exact small.
    + exact copy.
    + exact search.
    + reflexivity.
    + reflexivity.
    + exact write.
    + exact scan.
  - exact (conj hit (conj now_readable kept)).
Qed.

(* Both pointers may be null when there is no byte to copy or to read. *)
Theorem empty_call (p: Clight.program) (built: linked p)
    (m: mem) (c: int) (small: Int.zero_ext 8 c = c) :
  Clight2.eval_funcall (globalenv p) m (Internal f_copy_find)
    [Vnullptr; Vnullptr; Vlong Int64.zero; Vint c] E0 m (Vlong Int64.zero).
Proof.
  destruct built as [_ [_ [copy search]]].
  assert (view: Search.readable m Vnullptr 0 (fun _ => Int.zero)).
  { left. split; reflexivity. }
  destruct (Search.find_byte_first (globalenv p) m Vnullptr 0 c (fun _ => Int.zero)
    (Int64.unsigned_range_2 Int64.zero)
    view) as (j & [[lo hi] _] & scan).
  assert (j = 0) by lia. subst j.
  eapply use_results with (copy:=Internal copy_bytes.f_copy_bytes)
                          (search:=Internal find_byte.f_find_byte).
  - left. reflexivity.
  - left. reflexivity.
  - exact small.
  - exact copy.
  - exact search.
  - reflexivity.
  - reflexivity.
  - apply Copy.copy_bytes_empty.
  - exact scan.
Qed.

Print Assumptions copy_then_search.
Print Assumptions empty_call.
