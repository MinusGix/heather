(* Twelve more functions in the unchanged getter translation unit.
   Compute field offsets from the exported types. Keep three cases
   distinct: returning a word, a stored pointer or an address. *)
From Coq Require Import List ZArith.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import access Accessors.
Import ListNotations.
Local Open Scope Z_scope.

Definition address b ofs delta := Vptr b (Ptrofs.add ofs (Ptrofs.repr delta)).
Definition direct (g: genv) (get: function) (delta: Z) (chunk: memory_chunk)
                  (values: val -> Prop) :=
  forall m b ofs v, values v ->
    Mem.loadv chunk m (address b ofs delta) = Some v ->
    Clight2.eval_funcall g m (Internal get) [Vptr b ofs] E0 m v.
Definition word (v: val) := exists i, v = Vint i.
Definition wide (v: val) := exists i, v = Vlong i.

(* Use the identifiers and result type of the actual Efield. *)
Definition placed (g: genv) tag name delta :=
  exists co, (genv_cenv g)!tag = Some co /\
             field_offset g name (co_members co) = Errors.OK (delta, Full).

Definition position (g: genv) tag name :=
  match (genv_cenv g)!tag with
  | Some co =>
      match field_offset g name (co_members co) with
      | Errors.OK (offset, Full) => Some offset
      | _ => None
      end
  | None => None
  end.

Lemma position_ok g tag name delta :
  position g tag name = Some delta -> placed g tag name delta.
Proof.
  unfold position, placed. destruct ((genv_cenv g)!tag) as [co|]; [|discriminate].
  destruct (field_offset g name (co_members co)) as [[ofs bf]|] eqn:pos; [|discriminate].
  destruct bf; try discriminate. intro eq. inversion eq. subst.
  exists co. split; [reflexivity|exact pos].
Qed.

Lemma member_lvalue g le m b ofs tag arg name ty delta
      (p: le!arg = Some (Vptr b ofs)) (pos: placed g tag name delta) :
  let rec := Tstruct tag noattr in
  eval_lvalue g empty_env le m
    (Efield (Ederef (Etempvar arg (tptr rec)) rec) name ty)
    b (Ptrofs.add ofs (Ptrofs.repr delta)) Full.
Proof.
  intros. destruct pos as (co & h & field).
  eapply eval_Efield_struct.
  - eapply eval_Elvalue.
    + eapply eval_Ederef. eapply eval_Etempvar. exact p.
    + apply deref_loc_copy. reflexivity.
  - reflexivity.
  - exact h.
  - exact field.
Qed.

Ltac member_at ptr pos d :=
  eapply member_lvalue with (b:=ptr) (ofs:=pos) (delta:=d);
    [reflexivity | apply position_ok; vm_compute; reflexivity].

Ltac read_slot b ofs delta value load :=
  eapply exec_Sset with (v:=value); eapply eval_Elvalue;
    [member_at b ofs delta | eapply deref_loc_value; [reflexivity|exact load]].

Ltac getter :=
  match goal with
  | |- direct _ ?f ?delta _ _ =>
    let m := fresh "m" in let b := fresh "b" in let ofs := fresh "ofs" in
    let v := fresh "v" in let shape := fresh "shape" in let load := fresh "load" in
    intros m b ofs v shape load;
    eapply eval_funcall_internal with (m2:=m) (out:=Out_return (Some (v, fn_return f)));
    [entry
    |eapply exec_Sseq_1 with (t1:=E0) (t2:=E0);
     [read_slot b ofs delta v load | eapply exec_Sreturn_some; eapply eval_Etempvar; reflexivity]
    |split; [discriminate|first [destruct shape as (i & ->); reflexivity |
                                destruct shape as [->|(block' & offset' & ->)]; reflexivity]]
    |reflexivity]
  end.

(* Clight spells both nonnegative enum results tint. These theorems
   concern their Vint bits. The compiler profile still matters when
   interpreting a subsequent C expression involving an enum. *)
Theorem getters :
  direct ge f_uv_handle_get_type 16 Mint32 word /\
  direct ge f_uv_handle_get_loop 8 Mptr payload /\
  direct ge f_uv_req_get_type 8 Mint32 word /\
  direct ge f_uv_stream_get_write_queue_size 96 Mint64 wide /\
  direct ge f_uv_udp_get_send_queue_size 96 Mint64 wide /\
  direct ge f_uv_udp_get_send_queue_count 104 Mint64 wide /\
  direct ge f_uv_process_get_pid 104 Mint32 word /\
  direct ge f_uv_fs_get_type 64 Mint32 word /\
  direct ge f_uv_fs_get_result 88 Mint64 wide /\
  direct ge f_uv_fs_get_ptr 96 Mptr payload /\
  direct ge f_uv_fs_get_path 104 Mptr payload.
Proof. repeat split; getter. Qed.

(* The Clight address calculation itself executes without any load.
   Asserting a C subobject exists still requires a live enclosing record. *)
Theorem statbuf m b ofs :
  fetch f_uv_fs_get_statbuf m b ofs (address b ofs 112).
Proof.
  unfold fetch, address.
  eapply eval_funcall_internal with (m2:=m)
    (out:=Out_return (Some (Vptr b (Ptrofs.add ofs (Ptrofs.repr 112)), fn_return f_uv_fs_get_statbuf))).
  - entry.
  - eapply exec_Sreturn_some. apply eval_Eaddrof. member_at b ofs 112.
  - split; [discriminate|reflexivity].
  - reflexivity.
Qed.

Theorem fs_shape : dimensions _uv_fs_s = (440, 8).
Proof. vm_compute. reflexivity. Qed.

Print Assumptions getters.
Print Assumptions statbuf.
Print Assumptions fs_shape.
