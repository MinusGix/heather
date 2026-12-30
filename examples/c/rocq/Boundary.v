(* Allocate the private state and initialize just the four fields in
   the Cerberus experiment. Leave every other byte unspecified. *)
From Coq Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import gzlib EndOfFile Position.
Import ListNotations.
Local Open Scope Z_scope.

Definition prepared (start: mem) (mode: int) (pos: int64) (past: int) (skip: int64)
                    (m: mem) (b: block) :=
  exists m0 m1 m2 m3,
    Mem.alloc start 0 (sizeof ge state) = (m0, b) /\
    Mem.store Mint32 m0 b 24 (Vint mode) = Some m1 /\
    Mem.store Mint64 m1 b 16 (Vlong pos) = Some m2 /\
    Mem.store Mint32 m2 b 92 (Vint past) = Some m3 /\
    Mem.store Mint64 m3 b 112 (Vlong skip) = Some m.

Ltac available alloc multiple :=
  eapply Mem.valid_access_implies;
  [eapply Mem.valid_access_alloc_same; [exact alloc | lia | simpl; lia | exists multiple; reflexivity]
  |constructor].

Ltac unchanged put :=
  rewrite (Mem.load_store_other _ _ _ _ _ _ put) by (right; simpl; lia).

Lemma prepare (start: mem) mode pos past skip :
  exists m b, prepared start mode pos past skip m b /\
    Mem.weak_valid_pointer m b (Ptrofs.unsigned Ptrofs.zero) = true /\
    load_int m b Ptrofs.zero 24 mode /\
    load_long m b Ptrofs.zero 16 pos /\
    load_int m b Ptrofs.zero 92 past /\
    load_long m b Ptrofs.zero 112 skip.
Proof.
  destruct (Mem.alloc start 0 248) as (m0, b) eqn:a.
  assert (v0: Mem.valid_access m0 Mint32 b 24 Writable) by (available a 6).
  destruct (Mem.valid_access_store _ _ _ _ (Vint mode) v0) as (m1 & h1).
  assert (v1: Mem.valid_access m1 Mint64 b 16 Writable).
  { eapply Mem.store_valid_access_1; [exact h1|]. available a 2. }
  destruct (Mem.valid_access_store _ _ _ _ (Vlong pos) v1) as (m2 & h2).
  assert (v2: Mem.valid_access m2 Mint32 b 92 Writable).
  { eapply Mem.store_valid_access_1; [exact h2|].
    eapply Mem.store_valid_access_1; [exact h1|]. available a 23. }
  destruct (Mem.valid_access_store _ _ _ _ (Vint past) v2) as (m3 & h3).
  assert (v3: Mem.valid_access m3 Mint64 b 112 Writable).
  { eapply Mem.store_valid_access_1; [exact h3|].
    eapply Mem.store_valid_access_1; [exact h2|].
    eapply Mem.store_valid_access_1; [exact h1|]. available a 14. }
  destruct (Mem.valid_access_store _ _ _ _ (Vlong skip) v3) as (m & h4).
  exists m, b. repeat split.
  - exists m0, m1, m2, m3. rewrite (proj1 dimensions). auto.
  - apply Mem.valid_pointer_implies, Mem.valid_pointer_valid_access.
    change (Mem.valid_access m Mint8unsigned b 0 Nonempty).
    eapply Mem.store_valid_access_1; [exact h4|].
    eapply Mem.store_valid_access_1; [exact h3|].
    eapply Mem.store_valid_access_1; [exact h2|].
    eapply Mem.store_valid_access_1; [exact h1|]. available a 0.
  - change (Mem.load Mint32 m b 24 = Some (Vint mode)).
    unchanged h4. unchanged h3. unchanged h2.
    rewrite (Mem.load_store_same _ _ _ _ _ _ h1). reflexivity.
  - change (Mem.load Mint64 m b 16 = Some (Vlong pos)).
    unchanged h4. unchanged h3.
    rewrite (Mem.load_store_same _ _ _ _ _ _ h2). reflexivity.
  - change (Mem.load Mint32 m b 92 = Some (Vint past)).
    unchanged h4. rewrite (Mem.load_store_same _ _ _ _ _ _ h3). reflexivity.
  - change (Mem.load Mint64 m b 112 = Some (Vlong skip)).
    rewrite (Mem.load_store_same _ _ _ _ _ _ h4). reflexivity.
Qed.

(* Two actual executions. The overflow case is a Clight result only.
   In the other case the conditional expression bypasses the skip. *)
Theorem at_maximum (start: mem) (past: int) :
  exists m b,
    prepared start (Int.repr 7247) (Int64.repr Int64.max_signed) past Int64.one m b /\
    Clight2.eval_funcall ge m (Internal f_gztell64) [Vptr b Ptrofs.zero] E0 m
      (Vlong (if Int.eq past Int.zero
              then Int64.repr Int64.min_signed
              else Int64.repr Int64.max_signed)).
Proof.
  destruct (prepare start (Int.repr 7247) (Int64.repr Int64.max_signed) past Int64.one)
    as (m & b & init & valid & tag & pos & flag & skip).
  exists m, b. split; [exact init |].
  assert (same: (if Int.eq past Int.zero then Int64.repr Int64.min_signed
                 else Int64.repr Int64.max_signed) =
                advance (Int64.repr Int64.max_signed) past Int64.one).
  { unfold advance. destruct (Int.eq past Int.zero).
    - apply Int64.same_if_eq. reflexivity.
    - now rewrite Int64.add_zero. }
  rewrite same.
  eapply gztell64_active; [exact valid | exact tag | reflexivity | exact pos | exact flag | intros; exact skip].
Qed.

Print Assumptions at_maximum.
