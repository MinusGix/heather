(* zlib 1.3.2, zutil.c. The file contains several other string literals. *)
From Coq Require Import List ZArith.
From compcert Require Import Clight.
Require Import StringResult zutil.
Import ListNotations.
Local Open Scope Z_scope.

Theorem zlib_string :
  static_string zutil.prog f_zlibVersion [49; 46; 51; 46; 50; 0].
Proof. string_result zutil.prog ___stringlit_10 v___stringlit_10. Qed.

Print Assumptions zlib_string.
