(* A result about a real global block, independent of the allocation
   number assigned when the Clight file is elaborated. *)
From Coq Require Import List ZArith.
From compcert Require Import Coqlib Maps Integers AST Values Memdata Memtype Memory Events
  Ctypes Cop Globalenvs Clight ClightBigstep Clightdefs.
Import ListNotations.
Local Open Scope Z_scope.

Definition static_string (p: Clight.program) (f: function) (s: list Z) :=
  (exists m, Genv.init_mem p = Some m) /\
  exists b,
    (forall m, Clight2.eval_funcall (Clight.globalenv p) m (Internal f) [] E0 m
                 (Vptr b Ptrofs.zero)) /\
    forall m, Genv.init_mem p = Some m ->
      let n := Z.of_nat (length s) in
      Mem.range_perm m b 0 n Cur Readable /\
      (forall ofs k, ~Mem.perm m b ofs k Writable) /\
      Mem.loadbytes m b 0 n = Some (inj_bytes (map Byte.repr s)).

Lemma contents (p: Clight.program) b gv s
    (info: Genv.find_var_info (Genv.globalenv p) b = Some gv)
    (immutable: Genv.perm_globvar gv = Readable)
    (ordinary: gvar_volatile gv = false)
    (size: init_data_list_size (gvar_init gv) = Z.of_nat (length s))
    (initial: Genv.bytes_of_init_data_list (Genv.globalenv p) (gvar_init gv) =
              inj_bytes (map Byte.repr s)) :
  forall m, Genv.init_mem p = Some m ->
    let n := Z.of_nat (length s) in
    Mem.range_perm m b 0 n Cur Readable /\
    (forall ofs k, ~Mem.perm m b ofs k Writable) /\
    Mem.loadbytes m b 0 n = Some (inj_bytes (map Byte.repr s)).
Proof.
  intros m init n.
  destruct (Genv.init_mem_characterization p b info init)
    as (read & bound & _ & bytes).
  unfold n. rewrite <- size. rewrite immutable in read, bound.
  split; [exact read|]. split.
  - intros ofs k w. destruct (bound ofs k _ w) as [_ order]. inversion order.
  - rewrite <- initial. exact (bytes ordinary).
Qed.

(* Check the sufficient conditions in Globalenvs. This avoids reducing
   the concrete contents and permissions of the entire initial memory. *)
Section Initial.
Variable p : Clight.program.

Definition resolved (i: init_data) : bool :=
  match i with
  | Init_addrof name _ =>
      match PTree.get name (prog_defmap p) with
      | Some _ => true | None => false
      end
  | _ => true
  end.

Fixpoint aligned (pos: Z) (xs: list init_data) : bool :=
  match xs with
  | [] => true
  | x :: tail =>
      Z.eqb (pos mod Genv.init_data_alignment x) 0 &&
      aligned (pos + init_data_size x) tail
  end.

Lemma aligned_sound xs pos :
  aligned pos xs = true -> Genv.init_data_list_aligned pos xs.
Proof.
  revert pos. induction xs as [|x tail IH]; intros pos h; [exact I|].
  apply Bool.andb_true_iff in h as [good rest]. split.
  - apply Z.mod_divide; [destruct x; discriminate|apply Z.eqb_eq; exact good].
  - apply IH. exact rest.
Qed.

Definition ready (entry: ident * globdef Clight.fundef type) : bool :=
  match snd entry with
  | Gfun _ => true
  | Gvar v => aligned 0 (gvar_init v) && forallb resolved (gvar_init v)
  end.

Lemma initialized :
  forallb ready (prog_defs p) = true -> exists m, Genv.init_mem p = Some m.
Proof.
  intro h. apply Genv.init_mem_exists. intros id v inside.
  rewrite forallb_forall in h. specialize (h (id, Gvar v) inside).
  unfold ready in h. cbn [snd] in h.
  apply Bool.andb_true_iff in h as [align syms].
  split; [apply aligned_sound; exact align |].
  intros i o present. rewrite forallb_forall in syms.
  specialize (syms (Init_addrof i o) present). unfold resolved in syms.
  destruct (PTree.get i (prog_defmap p)) as [g|] eqn:found; [|discriminate].
  apply Genv.find_def_symbol in found as [b [loc _]]. eauto.
Qed.

Lemma locate name gv :
  PTree.get name (prog_defmap p) = Some (Gvar gv) ->
  exists b, Genv.find_symbol (Genv.globalenv p) name = Some b /\
            Genv.find_var_info (Genv.globalenv p) b = Some gv.
Proof.
  intro h. apply Genv.find_def_symbol in h as [b [loc info]].
  exists b. split; [exact loc|apply Genv.find_var_info_iff; exact info].
Qed.
End Initial.

Ltac enter_empty :=
  eapply eval_funcall_internal;
  [eapply function_entry2_intro;
   [apply list_norepet_nil|apply list_norepet_nil
   |unfold list_disjoint; intros x y h; inversion h|apply alloc_variables_nil|reflexivity]
  | | | ].

Ltac string_result p name data :=
  split; [apply initialized; reflexivity|];
  let b := fresh "block" in
  let loc := fresh "loc" in
  let info := fresh "info" in
  destruct (locate p name data eq_refl) as [b [loc info]];
  exists b; split;
  [intro; enter_empty;
   [eapply exec_Sreturn_some; eapply eval_Elvalue;
    [eapply eval_Evar_global; [reflexivity|exact loc]|apply deref_loc_reference; reflexivity]
   |split; [discriminate | reflexivity]|reflexivity]
  |eapply contents; [exact info|reflexivity|reflexivity|reflexivity|reflexivity]].
