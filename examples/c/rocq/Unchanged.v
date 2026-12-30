(* CN needs a compound statement for proof commands. Compare the two
   independently generated Clight function bodies, types and temporaries. *)
Require Import copy_bytes annotated.

Theorem same_function : copy_bytes.f_copy_bytes = annotated.f_copy_bytes.
Proof. reflexivity. Qed.

Print Assumptions same_function.
