(* libuv 1.52.1, src/version.c. The same export contains a calculation
   on integer literals and a pointer to a statically allocated array. *)
From Coq Require Import List ZArith.
From compcert Require Import Coqlib Maps Integers AST Values Memory Events Ctypes Cop
  Clight ClightBigstep Clightdefs.
Require Import StringResult version.
Import ListNotations.
Local Open Scope Z_scope.

Theorem uv_number m :
  Clight2.eval_funcall (Clight.globalenv version.prog) m (Internal f_uv_version)
    [] E0 m (Vint (Int.repr 78849)).
Proof.
  enter_empty.
  - eapply exec_Sreturn_some.
    cbn [fn_body f_uv_version].
    repeat first [apply eval_Econst_int | eapply eval_Ebinop | reflexivity].
  - split; [discriminate | reflexivity].
  - reflexivity.
Qed.

Theorem uv_string :
  static_string version.prog f_uv_version_string [49; 46; 53; 50; 46; 49; 0].
Proof. string_result version.prog ___stringlit_1 v___stringlit_1. Qed.

Print Assumptions uv_number.
Print Assumptions uv_string.
