(* Dump a HOL4 theory's datatypes and definitions as typed S-expressions.
   usage: set EXPORT_THY and EXPORT_OUT, then `use` this file with the theory loaded.
   EXPORT_SOURCE ("repository@commit;repository@commit") is written first, so a
   dump says which sources it was taken from. *)
open HolKernel boolLib;

val thys = String.tokens (fn c => c = #",") (valOf (OS.Process.getEnv "EXPORT_THY"));
val out = TextIO.openOut (valOf (OS.Process.getEnv "EXPORT_OUT"));
fun pr s = TextIO.output (out, s);

fun q s = "\"" ^ String.translate (fn #"\"" => "\\\"" | #"\\" => "\\\\" | c => str c) s ^ "\"";

fun ty2s ty =
  if is_vartype ty then "(tv " ^ q (dest_vartype ty) ^ ")"
  else case Lib.total fcpSyntax.dest_int_numeric_type ty of
      SOME n => "(dim " ^ Int.toString n ^ ")"
    | NONE =>
      let val {Thy, Tyop, Args} = dest_thy_type ty
      in "(ty " ^ q (Thy ^ "$" ^ Tyop) ^ String.concat (map (fn a => " " ^ ty2s a) Args) ^ ")" end;

fun tm2s tm =
  if numSyntax.is_numeral tm then "(num " ^ Arbnum.toString (numSyntax.dest_numeral tm) ^ ")"
  else case dest_term tm of
      VAR (n, ty) => "(v " ^ q n ^ " " ^ ty2s ty ^ ")"
    | CONST {Name, Thy, Ty} => "(c " ^ q (Thy ^ "$" ^ Name) ^ " " ^ ty2s Ty ^ ")"
    | COMB (f, x) => "(a " ^ tm2s f ^ " " ^ tm2s x ^ ")"
    | LAMB (v, b) => "(l " ^ tm2s v ^ " " ^ tm2s b ^ ")";

fun export thy = let
  (* Types the theory declares, with constructors (and field names for records). *)
  val _ = List.app (fn (name, arity) =>
    let
      val probe = mk_thy_type {Thy = thy, Tyop = name,
                               Args = List.tabulate (arity, fn i => mk_vartype ("'a" ^ Int.toString i))}
      val cons = TypeBase.constructors_of probe handle _ => []
      val fields = map #1 (TypeBase.fields_of probe) handle _ => []
    in
      pr ("(datatype " ^ q (thy ^ "$" ^ name) ^ " " ^ Int.toString arity ^ "\n  (constructors" ^
          String.concat (map (fn c => "\n    " ^ tm2s c) cons) ^ ")\n  (fields" ^
          String.concat (map (fn f => " " ^ q f) fields) ^ "))\n")
    end) (Theory.types thy)
  val _ = List.app (fn (name, th) =>
    pr ("(definition " ^ q (thy ^ "$" ^ name) ^ "\n  (hyps " ^ Int.toString (length (hyp th)) ^ ")\n  " ^
        tm2s (concl th) ^ ")\n")) (DB.definitions thy)
  (* Recursion equations the definition package proves are stored as theorems named *_def. *)
  val _ = List.app (fn (name, th) =>
    if String.isSuffix "_def" name
    then pr ("(theorem " ^ q (thy ^ "$" ^ name) ^ " (hyps " ^ Int.toString (length (hyp th)) ^ ")\n  " ^
             tm2s (concl th) ^ ")\n")
    else pr ("(theorem " ^ q (thy ^ "$" ^ name) ^ " (hyps " ^ Int.toString (length (hyp th)) ^ "))\n"))
    (DB.theorems thy)
  in () end;

val _ = List.app (fn src => pr ("(source " ^ q src ^ ")\n"))
  (String.tokens (fn c => c = #";") (Option.getOpt (OS.Process.getEnv "EXPORT_SOURCE", "")));
val _ = List.app export thys;
val _ = TextIO.closeOut out;
