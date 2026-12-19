-- Copyright 2026 The Heather Authors
-- SPDX-License-Identifier: Apache-2.0
--
-- Writes lib/_tests/x86/x86_config_tests.hthr (argument `config`) and
-- lib/_tests/x86/x86_state_tests.hthr (argument `state`): the results the
-- upstream Lean definitions of X86/Config and X86/State give on chosen
-- inputs, as Heather theorems about lib/x86/config and lib/x86/state. Run by
-- scripts/lean-import/vectors.sh, which also writes the copy's spelling in
-- place of each `⟦c:X86.Some.name⟧` printed here (lib/x86/README.md §5).
import Lean
import X86.Config.Quirk
import X86.State.Interrupt
import X86.State.Apic
import X86.State.Tiles
import X86.State.Uintr

/-! Names. The copy spells a constructor or a definition by the importer's rules, which this
program does not restate: it prints the Lean name as `⟦c:…⟧` for a constructor and `⟦d:…⟧` for a
definition. -/

open Lean Elab Term in
/-- The function from a value of an inductive type to its constructor's name. -/
elab "ctorName% " t:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  let some (.inductInfo iv) := (← getEnv).find? n | throwError "{n} is not an inductive type"
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for c in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? c | throwError "{c} is not a constructor"
    let holes : Array (TSyntax `term) := Array.replicate cv.numFields (← `(_))
    let name := Syntax.mkStrLit s!"⟦c:{c}⟧"
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $(mkCIdent c) $holes* => $name))
  elabTerm (← `(fun (x : $t) => match x with $alts:matchAlt*)) none

open Lean Elab Term in
/-- The constructors of an inductive type that take no arguments. -/
elab "ctors% " t:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  let some (.inductInfo iv) := (← getEnv).find? n | throwError "{n} is not an inductive type"
  let mut cs : Array (TSyntax `term) := #[]
  for c in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? c | throwError "{c} is not a constructor"
    if cv.numFields == 0 then cs := cs.push (mkCIdent c)
  elabTerm (← `(([$cs,*] : List $t))) none

open Lean Elab Term in
/-- The definitions `T.x : T`, each with its name, in the order of the names. -/
elab "constsOf% " t:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo t
  let found := (← getEnv).constants.fold (init := (#[] : Array Name)) fun acc c info =>
    if c.getPrefix == n && info.type.isConstOf n && info.hasValue && !c.isInternal then acc.push c
    else acc
  let found := found.qsort fun a b => a.toString < b.toString
  let items : Array (TSyntax `term) ← found.mapM fun c =>
    `(($(Syntax.mkStrLit s!"⟦d:{c}⟧"), $(mkCIdent c)))
  elabTerm (← `(([$items,*] : List (String × $t)))) none

/-- A value of the model as the Heather expression for it. -/
class ToH (α : Type) where
  h : α → String

open Lean Elab Command in
/-- `derive_h T` writes `ToH T` for an inductive type or structure without parameters: a
constructor's name, then its arguments in order. The copy declares a record's fields in the
source's order and builds it by the type's name, which is what the name pass writes for `T.mk`. -/
elab "derive_h " t:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let some (.inductInfo iv) := (← getEnv).find? n | throwError "{n} is not an inductive type"
  if iv.numParams != 0 || iv.numIndices != 0 then throwError "{n} has parameters"
  let mut alts : Array (TSyntax ``Parser.Term.matchAlt) := #[]
  for c in iv.ctors do
    let some (.ctorInfo cv) := (← getEnv).find? c | throwError "{c} is not a constructor"
    let vars : Array (TSyntax `term) := (Array.range cv.numFields).map fun i =>
      ⟨(mkIdent (Name.mkSimple s!"a{i}")).raw⟩
    let parts : Array (TSyntax `term) ← vars.mapM fun v => `(ToH.h $v)
    let name := Syntax.mkStrLit s!"⟦c:{c}⟧"
    let rhs ← if cv.numFields == 0 then `($name)
      else `($name ++ "(" ++ ", ".intercalate [$parts,*] ++ ")")
    alts := alts.push (← `(Parser.Term.matchAltExpr| | $(mkCIdent c) $vars* => $rhs))
  elabCommand (← `(instance : ToH $t := ⟨fun x => match x with $alts:matchAlt*⟩))

open X86

/-! Printing. -/

instance : ToH Bool := ⟨fun b => if b then "True" else "False"⟩
instance : ToH Nat := ⟨toString⟩
instance {n : Nat} : ToH (Bits n) := ⟨fun x => s!"Bits::ofNat({n}, {x.toNat})"⟩
instance {α : Type} [ToH α] : ToH (Option α) := ⟨fun | some x => s!"Some({ToH.h x})" | none => "None"⟩
instance {α : Type} [ToH α] : ToH (List α) := ⟨fun xs => "[" ++ ", ".intercalate (xs.map ToH.h) ++ "]"⟩
instance {α β : Type} [ToH α] [ToH β] : ToH (α × β) := ⟨fun p => s!"Pair({ToH.h p.1}, {ToH.h p.2})"⟩

/-- `ToH.h`, by a short name. -/
def hh {α : Type} [ToH α] (x : α) : String := ToH.h x

def hw (n v : Nat) : String := s!"Bits::ofNat({n}, {v})"

def hb {n : Nat} (x : Bits n) : String := hw n x.toNat

def hbool (b : Bool) : String := if b then "True" else "False"

def hlist (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def hnats (xs : List Nat) : String := hlist (xs.map toString)

def hopt {α : Type} (f : α → String) : Option α → String
  | some x => s!"Some({f x})"
  | none => "None"

def row (name expr value : String) : String :=
  s!"theorem {name}(): {expr} = {value} " ++ "{ refl }"

def number (stem : String) (rows : List (String × String)) : List String :=
  rows.zipIdx.map fun r => row s!"{stem}_{r.2}" r.1.1 r.1.2

def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

/-! Inputs. -/

def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- No bits, all of them, the two alternations, each bit alone, and four words nobody chose. A
register's `ofBits` and `toBits` name every bit position between them, so each position meets a
word in which it alone is set. -/
def words (n : Nat) : List Nat :=
  [0, 2 ^ n - 1, (2 ^ n - 1) / 3, (2 ^ n - 1) / 3 * 2]
  ++ (List.range n).map (2 ^ ·)
  ++ (List.range 4).map fun i => lcg (lcg (n + i)) % 2 ^ n

/-- The same without the single bits, for the functions that are asked about each word several
times over. -/
def fewWords (n : Nat) : List Nat :=
  [0, 2 ^ n - 1, (2 ^ n - 1) / 3, (2 ^ n - 1) / 3 * 2] ++ (List.range 6).map fun i => lcg (lcg (n + i)) % 2 ^ n

/-- A register read from a word and written back. -/
def roundTrip (stem ty : String) (n : Nat) (f : Bits n → Bits n) : List String :=
  number stem ((words n).map fun w => (s!"{ty}::ofBits({hw n w}).toBits()", hb (f (Bits.ofNat n w))))

/-! ## Config -/

def hCpuidReg := ctorName% CpuidReg
def hVendor := ctorName% Vendor
def hPolicy := ctorName% Policy
def hChipResult := ctorName% ChipResult

def hChoice : Choice → String
  | .free r => s!"⟦c:X86.Choice.free⟧({hChipResult r})"
  | d => (ctorName% Choice) d

/-- Every choice: the named ones, and `free` at each result a chip defines. -/
def choices : List Choice := ctors% Choice ++ (ctors% ChipResult).map .free
def hQuirk := ctorName% Quirk

def features : List (String × Feature) := constsOf% Feature

def result : CpuidResult := ⟨0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32, 0xFFFFFFFF#32⟩

def hresult : String :=
  "CpuidResult(Bits::allOnes(32), Bits::allOnes(32), Bits::allOnes(32), Bits::allOnes(32))"

def featureRows : List String :=
  -- every feature's leaf, subleaf, register and bit
  number "feature" (features.map fun (name, f) =>
      (name, s!"Feature({f.leaf}, {f.subleaf}, {hCpuidReg f.reg}, {f.bit})"))
  ++ number "cpuid_get" ((ctors% CpuidReg).map fun r =>
      (s!"CpuidResult(Bits::ofNat(32, 1), Bits::ofNat(32, 2), Bits::ofNat(32, 3), Bits::ofNat(32, 4)).get({hCpuidReg r})",
        hb ((⟨1#32, 2#32, 3#32, 4#32⟩ : CpuidResult).get r)))
  -- one feature of each register and bit position cleared from a result of all ones
  ++ number "cpuid_without" ((features.filter fun (_, f) => f.leaf == 7 || f.leaf == 1).flatMap fun (name, f) =>
      (ctors% CpuidReg).map fun r =>
        (s!"{hresult}.without({name}).get({hCpuidReg r})", hb ((result.without f).get r)))

def configRows : List String :=
  number "vendor_signature" ((ctors% Vendor).map fun v =>
      (s!"{hVendor v}.signature()", hb v.signature))
  ++ number "vendor_signatureEnd" ((ctors% Vendor).map fun v =>
      (s!"{hVendor v}.signatureEnd()", hb v.signatureEnd))

def profileRows : List String :=
  number "policy_admits" ((cross (ctors% Policy) [false, true]).map fun (p, b) =>
      (s!"{hPolicy p}.admits({hbool b})", hbool (p.admits b)))
  ++ number "policy_pick" ((cross (ctors% Policy) [false, true]).map fun (p, b) =>
      (s!"{hPolicy p}.pick({hbool b})", hbool (p.pick b)))
  ++ number "strict" ((choices.take 3).map fun d => (s!"Profile::strict({hChoice d})", hPolicy (Profile.strict d)))
  ++ number "all" ((choices.take 3).map fun d => (s!"Profile::all({hChoice d})", hPolicy (Profile.all d)))
  ++ number "allows" ((cross (ctors% Policy) (choices.take 3)).map fun (p, d) =>
      (s!"Profile::allows(λ _ => {hPolicy p}, {hChoice d})", hbool (Profile.allows (fun _ => p) d)))
  -- each assumption, at every choice, over the profile that allows everything
  ++ number "withExactTraps" (choices.map fun d =>
      (s!"Profile::withExactTraps(Profile::all, {hChoice d})", hPolicy (Profile.withExactTraps Profile.all d)))
  ++ number "withCurrentCode" (choices.map fun d =>
      (s!"Profile::withCurrentCode(Profile::all, {hChoice d})", hPolicy (Profile.withCurrentCode Profile.all d)))
  ++ number "withOrderedShootdowns" (choices.map fun d =>
      (s!"Profile::withOrderedShootdowns(Profile::all, {hChoice d})",
        hPolicy (Profile.withOrderedShootdowns Profile.all d)))
  ++ number "withOrderedStartup" (choices.map fun d =>
      (s!"Profile::withOrderedStartup(Profile::all, {hChoice d})", hPolicy (Profile.withOrderedStartup Profile.all d)))

def quirkRows : List String :=
  number "quirk_vendor" ((ctors% Quirk).map fun q => (s!"{hQuirk q}.vendor()", hVendor q.vendor))
  ++ number "quirk_liftedBy" ((ctors% Quirk).map fun q => (s!"{hQuirk q}.liftedBy()", hopt hChoice q.liftedBy))

/-! ## State -/

def hFlag := ctorName% Flag
def hBreakpointKind := ctorName% BreakpointKind
def hFloatException := ctorName% FloatException
def hRoundMode := ctorName% RoundMode
def hCodeSize := ctorName% CodeSize
def hControlFault := ctorName% ControlFault
def hExceptionClass := ctorName% ExceptionClass
def hDeliveryMode := ctorName% DeliveryMode
def hApicError := ctorName% ApicError
def hGpr := ctorName% Gpr
def hSeg := ctorName% Seg

def controlRows : List String :=
  roundTrip "flags" "Flags" 64 (fun x => (Flags.ofBits x).toBits)
  ++ roundTrip "systemFlags" "SystemFlags" 64 (fun x => (SystemFlags.ofBits x).toBits)
  ++ roundTrip "cr0" "Cr0" 64 (fun x => (Cr0.ofBits x).toBits)
  ++ roundTrip "cr3" "Cr3" 64 (fun x => (Cr3.ofBits x).toBits)
  ++ roundTrip "cr4" "Cr4" 64 (fun x => (Cr4.ofBits x).toBits)
  ++ number "efer_known" ((words 64).map fun w =>
      (s!"Efer::known({hw 64 w}).toBits()", hb (Efer.known (Bits.ofNat 64 w)).toBits))
  ++ number "efer_ofBits" ((words 64).map fun w =>
      (s!"Efer::ofBits({hw 64 w}).map(λ c => c.toBits())", hopt hb ((Efer.ofBits (Bits.ofNat 64 w)).map Efer.toBits)))
  ++ number "xcr0_ofBits" ((words 64).map fun w =>
      (s!"Xcr0::ofBits({hw 64 w}).map(λ c => c.toBits())", hopt hb ((Xcr0.ofBits (Bits.ofNat 64 w)).map Xcr0.toBits)))
  -- every setting of the twelve groups' low eight, and each of the others alone
  ++ number "xcr0_consistent" (((List.range 256) ++ [0x200, 0x20000, 0x40000, 0x60000, 0x80000, 0xE02FF]).map fun w =>
      (s!"Xcr0::ofBits({hw 64 w}).map(λ c => c.consistent())",
        hopt hbool ((Xcr0.ofBits (Bits.ofNat 64 w)).map Xcr0.consistent)))
  ++ number "flags_get" ((cross (fewWords 64) (ctors% Flag)).map fun (w, f) =>
      (s!"Flags::ofBits({hw 64 w}).get({hFlag f})", hbool ((Flags.ofBits (Bits.ofNat 64 w)).get f)))
  ++ number "flags_set" ((cross (cross [0, 2 ^ 64 - 1] [false, true]) (ctors% Flag)).map fun ((w, b), f) =>
      (s!"Flags::ofBits({hw 64 w}).set({hbool b}, {hFlag f}).toBits()",
        hb ((Flags.ofBits (Bits.ofNat 64 w)).set b f).toBits))
  ++ number "flags_only" ((cross (cross [0, 2 ^ 64 - 1] [false, true]) (ctors% Flag)).map fun ((w, b), f) =>
      (s!"Flags::only({hFlag f}, {hbool b}, Flags::ofBits({hw 64 w})).toBits()",
        hb (Flags.only f b (Flags.ofBits (Bits.ofNat 64 w))).toBits))
  ++ number "cr3_cacheBits" ((fewWords 64).map fun w =>
      (s!"Cr3::ofBits({hw 64 w}).cacheBits()", hb (Cr3.ofBits (Bits.ofNat 64 w)).cacheBits))
  ++ number "cr4_linearBits" ((fewWords 64 ++ [2 ^ 12]).map fun w =>
      (s!"Cr4::ofBits({hw 64 w}).linearBits()", toString (Cr4.ofBits (Bits.ofNat 64 w)).linearBits))
  ++ [row "efer_initial" "Efer::initial.toBits()" (hb Efer.initial.toBits)]

def dr7Words : List Nat :=
  fewWords 64 ++ [0x0000000000000001, 0x0000000000010002, 0x00000000000F0003, 0x0000000000200004,
    0x0000000000D00008, 0x00000000F0000040, 0x0000000030000080, 0x00000000FFFF00FF, 0x0000000055550055]

def debugRows : List String :=
  roundTrip "dr6" "Dr6" 64 (fun x => (Dr6.ofBits x).toBits)
  ++ roundTrip "dr7" "Dr7" 64 (fun x => (Dr7.ofBits x).toBits)
  ++ roundTrip "debugCtl" "DebugCtl" 64 (fun x => (DebugCtl.ofBits x).toBits)
  ++ number "dr7_kind" ((cross dr7Words [0, 1, 2, 3, 4]).map fun (w, i) =>
      (s!"Dr7::ofBits({hw 64 w}).kind({i})", hBreakpointKind ((Dr7.ofBits (Bits.ofNat 64 w)).kind i)))
  ++ number "dr7_enabled" (dr7Words.map fun w =>
      (s!"Dr7::ofBits({hw 64 w}).enabled()", hb (Dr7.ofBits (Bits.ofNat 64 w)).enabled))
  ++ number "dr7_length" ((cross dr7Words [0, 1, 2, 3, 4]).map fun (w, i) =>
      (s!"Dr7::ofBits({hw 64 w}).length({i})", toString ((Dr7.ofBits (Bits.ofNat 64 w)).length i)))
  ++ number "dr7_watchesReads" ((cross dr7Words [0, 1, 2, 3, 4]).map fun (w, i) =>
      (s!"Dr7::ofBits({hw 64 w}).watchesReads({i})", hbool ((Dr7.ofBits (Bits.ofNat 64 w)).watchesReads i)))
  ++ number "dr7_clearLocal" ((cross dr7Words [0, 1, 4, 5]).map fun (w, k) =>
      (s!"Dr7::ofBits({hw 64 w}).clearLocal({k}).toBits()", hb ((Dr7.ofBits (Bits.ofNat 64 w)).clearLocal k).toBits))
  ++ number "pendingBreakpoint_hits"
      [("⟦c:X86.PendingBreakpoint.no⟧.hits()", hb PendingBreakpoint.no.hits),
       ("⟦c:X86.PendingBreakpoint.perhaps⟧.hits()", hb PendingBreakpoint.perhaps.hits),
       ("⟦c:X86.PendingBreakpoint.unnamed⟧.hits()", hb PendingBreakpoint.unnamed.hits),
       (s!"⟦c:X86.PendingBreakpoint.matched⟧({hw 4 5}).hits()", hb (PendingBreakpoint.matched 5#4).hits)]
  ++ number "debugCtl_after" ((fewWords 64).map fun w =>
      (s!"DebugCtl::ofBits({hw 64 w}).afterDebugException().toBits()",
        hb (DebugCtl.ofBits (Bits.ofNat 64 w)).afterDebugException.toBits))
  ++ [row "debug_initial_dr6" "Debug::initial.dr6.toBits()" (hb Debug.initial.dr6.toBits),
      row "debug_initial_dr7" "Debug::initial.dr7.toBits()" (hb Debug.initial.dr7.toBits)]
  ++ number "debug_watching" ((cross dr7Words (ctors% BreakpointKind)).map fun (w, k) =>
      (s!"(Debug::initial with \{ dr7 = Dr7::ofBits({hw 64 w}) }).watching({hBreakpointKind k})",
        hnats ({ Debug.initial with dr7 := Dr7.ofBits (Bits.ofNat 64 w) }.watching k)))

def hExceptions (es : List FloatException) : String := hlist (es.map hFloatException)

def exceptionLists : List (List FloatException) :=
  [[], [.invalid], [.inexact, .invalid], [.denormal, .zeroDivide, .overflow, .underflow], FloatException.all]

def mxcsrRows : List String :=
  -- all 64 settings of the six exceptions
  number "floatExceptions" ((List.range 64).map fun w =>
      (s!"FloatExceptions::toBits(FloatExceptions::ofBits({hw 6 w}))", hb (FloatExceptions.ofBits (Bits.ofNat 6 w)).toBits))
  ++ number "floatExceptions_get" ((cross [0, 1, 2, 4, 8, 16, 32, 63] FloatException.all).map fun (w, e) =>
      (s!"FloatExceptions::ofBits({hw 6 w}).get({hFloatException e})", hbool ((FloatExceptions.ofBits (Bits.ofNat 6 w)).get e)))
  ++ number "floatExceptions_adding" ((cross [0, 5, 63] exceptionLists).map fun (w, es) =>
      (s!"FloatExceptions::toBits(FloatExceptions::adding(FloatExceptions::ofBits({hw 6 w}), {hExceptions es}))",
        hb ((FloatExceptions.ofBits (Bits.ofNat 6 w)).adding es).toBits))
  ++ number "positions" [("FloatException::positions.map(λ p => p.snd)", hnats (FloatException.positions.map (·.2)))]
  ++ number "roundMode_toBits" ((ctors% RoundMode).map fun m => (s!"{hRoundMode m}.toBits()", hb m.toBits))
  ++ number "roundMode_ofBits" ((List.range 4).map fun w =>
      (s!"RoundMode::ofBits({hw 2 w})", hRoundMode (RoundMode.ofBits (Bits.ofNat 2 w))))
  ++ roundTrip "mxcsr" "Mxcsr" 32 (fun x => (Mxcsr.ofBits x).toBits)
  ++ number "mxcsr_allMasked" ((fewWords 32).map fun w =>
      (s!"Mxcsr::ofBits({hw 32 w}).allMasked().toBits()", hb (Mxcsr.ofBits (Bits.ofNat 32 w)).allMasked.toBits))
  ++ number "mxcsr_flagging" ((cross [0, 0x1F80, 0xFFFFFFFF] exceptionLists).map fun (w, es) =>
      (s!"Mxcsr::ofBits({hw 32 w}).flagging({hExceptions es}).toBits()",
        hb ((Mxcsr.ofBits (Bits.ofNat 32 w)).flagging es).toBits))
  ++ [row "mxcsr_initial" "Mxcsr::initial.toBits()" (hb Mxcsr.initial.toBits),
      row "mxcsr_flushing" "Mxcsr::flushing.toBits()" (hb Mxcsr.flushing.toBits)]
  ++ number "isEarly" (FloatException.all.map fun e => (s!"{hFloatException e}.isEarly()", hbool e.isEarly))

def x87Rows : List String :=
  roundTrip "x87Control" "X87Control" 16 (fun x => (X87Control.ofBits x).toBits)
  -- the status word, read into the unit as it is after a reset and as it is with every exception unmasked
  ++ number "x87_statusWord" ((words 16).map fun w =>
      (s!"(X87::initial with \{ status = X87Status::ofBits({hw 16 w}) }).statusWord()",
        hb { X87.initial with status := X87Status.ofBits (Bits.ofNat 16 w) }.statusWord))
  ++ number "x87_statusWord_unmasked" ((words 16).map fun w =>
      (s!"(X87::initial with \{ status = X87Status::ofBits({hw 16 w}), control = X87Control::ofBits({hw 16 0}) }).statusWord()",
        hb { X87.initial with status := X87Status.ofBits (Bits.ofNat 16 w), control := X87Control.ofBits 0#16 }.statusWord))
  ++ number "x87_pending" ((cross [0, 1, 0x20, 0x3F, 0x80] [0, 0x37F, 0x37E, 0x35F]).map fun (s, c) =>
      (s!"(X87::initial with \{ status = X87Status::ofBits({hw 16 s}), control = X87Control::ofBits({hw 16 c}) }).pending()",
        hbool { X87.initial with status := X87Status.ofBits (Bits.ofNat 16 s), control := X87Control.ofBits (Bits.ofNat 16 c) }.pending))
  ++ [row "x87_initial_control" "X87::initial.control.toBits()" (hb X87.initial.control.toBits),
      row "x87_initial_statusWord" "X87::initial.statusWord()" (hb X87.initial.statusWord),
      row "x87_initial_tagWord" "X87::initial.tagWord()" (hb X87.initial.tagWord),
      row "x87_initial_shortTags" "X87::initial.shortTags()" (hb X87.initial.shortTags)]
  ++ number "x87_shortTags" ((words 8).map fun w =>
      (s!"X87::initial.withShortTags({hw 8 w}).shortTags()", hb (X87.initial.withShortTags (Bits.ofNat 8 w)).shortTags))
  ++ number "x87_tagWord" ((words 16).map fun w =>
      (s!"X87::initial.withTagWord({hw 16 w}).tagWord()", hb (X87.initial.withTagWord (Bits.ofNat 16 w)).tagWord))
  -- the four tags: empty, zero, a normal number, anything else
  ++ number "x87_tag" (([0, 1, 2 ^ 63, 2 ^ 63 + 2 ^ 64, 2 ^ 63 + 0x7FFF * 2 ^ 64, 2 ^ 64, 2 ^ 79, 2 ^ 79 + 2 ^ 63 + 2 ^ 64] : List Nat).flatMap fun v =>
      [(s!"(X87::initial with \{ reg = Table::const({hw 80 v}) }).tag({hw 3 2})",
          hb ({ X87.initial with reg := Table.const (Bits.ofNat 80 v) }.tag 2#3)),
       (s!"(X87::initial with \{ reg = Table::const({hw 80 v}) }).withShortTags({hw 8 4}).tag({hw 3 2})",
          hb (({ X87.initial with reg := Table.const (Bits.ofNat 80 v) }.withShortTags 4#8).tag 2#3))])
  ++ number "x87_physical" ((cross [0, 0x0800, 0x3800] [(st0, "st0"), (st1, "st1"), (st7, "st7")]).map fun (w, (i, hi)) =>
      (s!"(X87::initial with \{ status = X87Status::ofBits({hw 16 w}) }).physical({hi})",
        hb ({ X87.initial with status := X87Status.ofBits (Bits.ofNat 16 w) }.physical i)))

def selectors : List Nat := [0, 3, 4, 8, 0x10, 0x23, 0x2B, 0xFFFF]

def hSelector (w : Nat) : String := s!"Selector::ofBits({hw 16 w})"

def segments : List (String × Segment) :=
  (cross [0x10, 0x23] [0, 3]).flatMap (fun (s, d) =>
    [(s!"Segment::flatCode64({hSelector s}, {hw 2 d})", Segment.flatCode64 (.ofBits (Bits.ofNat 16 s)) (Bits.ofNat 2 d)),
     (s!"Segment::flatCode32({hSelector s}, {hw 2 d})", Segment.flatCode32 (.ofBits (Bits.ofNat 16 s)) (Bits.ofNat 2 d)),
     (s!"Segment::flatData({hSelector s}, {hw 2 d})", Segment.flatData (.ofBits (Bits.ofNat 16 s)) (Bits.ofNat 2 d))])
  ++ [(s!"Segment::null({hw 2 0})", Segment.null 0#2), (s!"Segment::null({hw 2 3})", Segment.null 3#2),
      (s!"Segment::initial({hSelector 0xF000}, {hw 64 0xFFFF0000})", Segment.initial (.ofBits 0xF000#16) 0xFFFF0000#64),
      (s!"Segment::v86({hSelector 0x1234})", Segment.v86 (.ofBits 0x1234#16))]

def segmentRows : List String :=
  roundTrip "selector" "Selector" 16 (fun x => (Selector.ofBits x).toBits)
  ++ roundTrip "star" "Star" 64 (fun x => (Star.ofBits x).toBits)
  ++ number "selector_null" ((List.range 4).map fun r =>
      (s!"Selector::null({hw 2 r}).toBits()", hb (Selector.null (Bits.ofNat 2 r)).toBits))
  ++ number "selector_isNull" (selectors.map fun w => (s!"{hSelector w}.isNull()", hbool (Selector.ofBits (Bits.ofNat 16 w)).isNull))
  ++ number "selector_plus" ((cross selectors [0, 1, 0x1FFF]).map fun (w, k) =>
      (s!"{hSelector w}.plus({hw 13 k}).toBits()", hb ((Selector.ofBits (Bits.ofNat 16 w)).plus (Bits.ofNat 13 k)).toBits))
  ++ number "visibleAt" ((cross (cross [0, 1, 3] [0x10, 0x11, 0x13]) [0, 1, 3]).map fun ((c, s), d) =>
      (s!"visibleAt({hw 2 c}, {hSelector s}, {hw 2 d})",
        hbool (visibleAt (Bits.ofNat 2 c) (.ofBits (Bits.ofNat 16 s)) (Bits.ofNat 2 d))))
  ++ number "segment_bits" (segments.flatMap fun (h, s) =>
      [(s!"{h}.selector.toBits()", hb s.selector.toBits), (s!"{h}.base", hb s.base), (s!"{h}.limit", hb s.limit),
       (s!"{h}.dpl", hb s.dpl), (s!"{h}.spareBits", hb s.spareBits)])
  ++ number "segment_kind" (segments.flatMap fun (h, s) =>
      [(s!"{h}.isCode()", hbool s.isCode), (s!"{h}.codeSize()", hCodeSize s.codeSize),
       (s!"{h}.conforming()", hbool s.conforming), (s!"{h}.readable()", hbool s.readable),
       (s!"{h}.writable()", hbool s.writable), (s!"{h}.big()", hbool s.big)])
  ++ number "segment_usableAt" ((cross segments [0, 3]).map fun ((h, s), c) =>
      (s!"{h}.usableAt({hw 2 c})", hbool (s.usableAt (Bits.ofNat 2 c))))
  ++ number "segment_runsAt" ((cross segments [0, 3]).map fun ((h, s), c) =>
      (s!"{h}.runsAt({hw 2 c})", hbool (s.runsAt (Bits.ofNat 2 c))))
  ++ number "segment_contains" ((cross segments [(0, 0), (0, 0xFFFF), (0xFFFF, 0x10000), (0, 0xFFFFFFFF), (0, 0x100000000)]).map
      fun ((h, s), (first, last)) => (s!"{h}.contains({first}, {last})", hbool (s.contains first last)))
  ++ [row "accessedBit" "Segment::accessedBit" (hb Segment.accessedBit),
      row "availableBit" "Segment::availableBit" (hb Segment.availableBit),
      row "longBit" "Segment::longBit" (hb Segment.longBit),
      row "granularBit" "Segment::granularBit" (hb Segment.granularBit)]

def otherRegisterRows : List String :=
  roundTrip "cetControl" "CetControl" 64 (fun x => (CetControl.ofBits x).toBits)
  ++ roundTrip "fredConfig" "FredConfig" 64 (fun x => (FredConfig.ofBits x).toBits)
  ++ roundTrip "lvtEntry" "LvtEntry" 64 (fun x => (LvtEntry.ofBits x).toBits)
  ++ [row "lvtEntry_initial" "LvtEntry::initial.toBits()" (hb LvtEntry.initial.toBits)]
  ++ number "deliveryMode_of" ((List.range 8).map fun m =>
      (s!"DeliveryMode::of({hw 32 (m * 256 + 0xFF)})", hDeliveryMode (DeliveryMode.of (Bits.ofNat 32 (m * 256 + 0xFF)))))
  ++ number "deliveryMode_toBits" ((ctors% DeliveryMode).map fun m => (s!"{hDeliveryMode m}.toBits()", hb m.toBits))
  ++ number "apicError_bit" ((ctors% ApicError).map fun e => (s!"{hApicError e}.bit()", toString e.bit))
  ++ number "logicalId" (([0, 1, 0xF, 0x10, 0x123, 0xFFFFF, 0xFFFFFFFF] : List Nat).map fun a =>
      (s!"logicalId({hw 32 a})", hb (logicalId (Bits.ofNat 32 a))))
  ++ number "priorityClass" (([0, 0xF, 0x10, 0x20, 0xFF] : List Nat).flatMap fun v =>
      [(s!"priorityClass({hw 8 v}).toNat()", toString (priorityClass (Bits.ofNat 8 v)).toNat),
       (s!"legalVector({hw 8 v}).toNat()", toString (legalVector (Bits.ofNat 8 v)).toNat)])
  ++ number "vectorSet_highest" (([0, 1, 2, 0x80, 2 ^ 32 + 5, 2 ^ 255, 2 ^ 255 + 2 ^ 254, 2 ^ 256 - 1] : List Nat).map fun v =>
      (s!"VectorSet::highest({hw 256 v})", hopt hb (VectorSet.highest (Bits.ofNat 256 v))))
  ++ number "controlFault" ((ctors% ControlFault).map fun c => (s!"{hControlFault c}.toBits()", hb c.toBits))
  ++ number "exceptionClass_ofVector" ((List.range 33).map fun v =>
      (s!"ExceptionClass::ofVector({v})", hExceptionClass (ExceptionClass.ofVector v)))

def regsRows : List String :=
  number "gpr_ofBits" ((List.range 32).map fun n => (s!"Gpr::ofBits({hw 5 n})", hGpr (Gpr.ofBits (Bits.ofNat 5 n))))
  ++ number "gpr_ofNumber" (([0, 4, 15, 16, 31, 32, 36] : List Nat).map fun n =>
      (s!"Gpr::ofNumber({n})", hGpr (Gpr.ofNumber n)))
  ++ number "gpr_number" ((ctors% Gpr).map fun g => (s!"{hGpr g}.number()", toString g.number))
  ++ number "seg_number" ((ctors% Seg).map fun s => (s!"{hSeg s}.number()", toString s.number))

/-! Values with arguments, printed by `ToH`. -/

derive_h Size32Up
derive_h Selector
derive_h ErrorIndex
derive_h ErrorCode
derive_h ControlFault
derive_h DebugCause
derive_h AccessKind
derive_h Privilege
derive_h Access
derive_h GuestAccessKind
derive_h GuestAccess
derive_h NestedFaultCause
derive_h NestedFault
derive_h PageFaultCause
derive_h Exception
derive_h ExceptionClass
derive_h SoftwareKind
derive_h InjectedKind
derive_h Injected
derive_h Interrupt
derive_h Asids
derive_h Destination
derive_h Trigger
derive_h ApicSignal
derive_h Lookup

def codes : List ErrorCode :=
  [ErrorCode.zero, ⟨.none, true⟩, ⟨.segment (.ofBits 0x2B#16), false⟩, ⟨.segment (.ofBits 0xFFFF#16), true⟩,
   ⟨.gate 0x80#8, false⟩, ⟨.gate 0xFF#8, true⟩]

def accesses : List Access :=
  [⟨.read, .user, .b64⟩, ⟨.write, .supervisor false, .b64⟩, ⟨.write, .supervisor true, .b32⟩,
   ⟨.execute, .user, .b64⟩, ⟨.execute, .implicit, .b32⟩, ⟨.shadowRead, .supervisor false, .b64⟩,
   ⟨.shadowWrite, .user, .b64⟩, ⟨.read, .implicit, .b64⟩]

def exceptions : List Exception :=
  [.divideError, .debug .singleStep, .debug .memory, .debug (.code 5#4), .boundRange, .invalidOpcode,
   .deviceNotAvailable, .xfd 0x60000#64, .doubleFault, .invalidTss ⟨.segment (.ofBits 0x2B#16), false⟩,
   .segmentNotPresent ⟨.gate 0x80#8, false⟩, .stackFault ErrorCode.zero,
   .generalProtection ⟨.segment (.ofBits 0x2B#16), true⟩, .generalProtection ErrorCode.zero,
   .pageFault 0x1000#64 ⟨.write, .user, .b64⟩ .notPresent,
   .pageFault 0xFFFF800000000000#64 ⟨.execute, .supervisor false, .b64⟩ .permissions,
   .x87Error, .alignmentCheck false, .alignmentCheck true, .simdError, .virtualization,
   .controlProtection .endbranch]

def interrupts : List Interrupt :=
  (exceptions.take 4).map .exception
  ++ [.exception .doubleFault, .exception (.pageFault 0x1000#64 ⟨.write, .user, .b64⟩ .notPresent),
      .software .interrupt 0x80#8, .software .trap 3#8, .software .systemCall 1#8, .external 0x20#8,
      .external 0xFF#8, .nmi 1#16, .injected ⟨.software, 0x21#8, none, .benign⟩,
      .injected ⟨.exception, 13#8, some 0#32, .contributory⟩, .injected ⟨.nmi, 2#8, none, .benign⟩]

def debugCauses : List DebugCause := [.singleStep, .memory, .registerAccess, .taskSwitch, .int1, .code 3#4]

def exceptionRows : List String :=
  number "errorCode_toBits" (codes.map fun c => (s!"{hh c}.toBits()", hh c.toBits))
  ++ number "exception_vector" (exceptions.map fun e => (s!"{hh e}.vector()", hh e.vector))
  ++ number "exception_withExternal" ((cross [false, true] exceptions).map fun (b, e) =>
      (s!"Exception::withExternal({hh b}, {hh e})", hh (e.withExternal b)))
  ++ number "exception_withoutIndex" (exceptions.map fun e => (s!"{hh e}.withoutIndex()", hh e.withoutIndex))
  ++ number "exception_inTask" (exceptions.map fun e => (s!"{hh e}.inTask()", hh e.inTask))
  ++ number "exception_protectionIndex" (exceptions.map fun e =>
      (s!"{hh e}.protectionIndex()", hh e.protectionIndex))
  ++ number "exception_isNestedPageFault" (exceptions.map fun e =>
      (s!"{hh e}.isNestedPageFault()", hh e.isNestedPageFault))
  ++ number "exception_class" (exceptions.map fun e => (s!"{hh e}.exceptionClass()", hh e.exceptionClass))
  -- every class of delivery against every exception
  ++ number "exception_escalate" ((cross exceptions (ctors% ExceptionClass)).map fun (e, k) =>
      (s!"{hh e}.escalate({hh k})", hh (e.escalate k)))
  ++ number "debugCause_isTrap" (debugCauses.map fun c => (s!"{hh c}.isTrap()", hh c.isTrap))
  ++ number "debugCause_record" ((cross debugCauses [(0, 0), (0xFFFF0FF0, 5)]).map fun (c, (w, others)) =>
      (s!"DebugCause::record(Dr6::ofBits({hw 64 w}), {hw 4 others}, {hh c}).toBits()",
        hh (c.record (Dr6.ofBits (Bits.ofNat 64 w)) (Bits.ofNat 4 others)).toBits))
  ++ number "interrupt_vector" (interrupts.map fun i => (s!"{hh i}.vector()", hh i.vector))
  ++ number "interrupt_isSoftware" (interrupts.map fun i => (s!"{hh i}.isSoftware()", hh i.isSoftware))
  ++ number "interrupt_isNmi" (interrupts.map fun i => (s!"{hh i}.isNmi()", hh i.isNmi))
  ++ number "interrupt_class" (interrupts.map fun i => (s!"{hh i}.exceptionClass()", hh i.exceptionClass))

def translationRows : List String :=
  number "access" (accesses.flatMap fun a =>
      [(s!"{hh a}.needsDirty()", hh a.needsDirty), (s!"{hh a}.isFetch()", hh a.isFetch),
       (s!"{hh a}.isShadow()", hh a.isShadow), (s!"{hh a}.stores()", hh a.stores), (s!"{hh a}.isUser()", hh a.isUser)])
  ++ number "lookup_linear" (([.linear 0x1000#64 ⟨.read, .user, .b64⟩, .physical 0x2000 .write] : List Lookup).map fun l =>
      (s!"{hh l}.linear_opt()", hh l.linear?))
  ++ number "asids_has" ((cross [0, 1, 7] ([.all, .allButZero, .only 0#32, .only 7#32] : List Asids)).map fun (a, s) =>
      (s!"Asids::has({hw 32 a}, {hh s})", hh (s.has (Bits.ofNat 32 a))))

def destinations : List Destination :=
  [.one 0#32, .one 0x23#32, .cluster 0x00020008#32, .cluster 0x00020001#32, .cluster 0xFFFFFFFF#32, .all,
   .allBut 0x23#32]

def apicRows : List String :=
  number "destination_includes" ((cross [0, 0x23, 0x20] destinations).map fun (a, d) =>
      (s!"Destination::includes({hw 32 a}, {hh d})", hh (d.includes (Bits.ofNat 32 a))))
  ++ number "apicSignal_boots" (([.init, .sipi 0x10#8, .nmi 2#8, .timer, .doorbell, .extInt 0x30#8, .fixed 0x40#8 .edge, .fixed 0x41#8 .level] : List ApicSignal).map
      fun s => (s!"{hh s}.boots()", hh s.boots))

/-- A tile configuration: palette, start row, and for each tile its row bytes and its rows. -/
def tileConfig (palette startRow : Nat) (tiles : List (Nat × Nat)) : Nat :=
  palette + startRow * 2 ^ 8
  + (tiles.zipIdx.map fun ((bytes, _), t) => bytes * 2 ^ (128 + 16 * t)).sum
  + (tiles.zipIdx.map fun ((_, rows), t) => rows * 2 ^ (384 + 8 * t)).sum

def tileConfigs : List Nat :=
  [0, tileConfig 1 0 [], tileConfig 1 0 (List.replicate 8 (64, 16)), tileConfig 1 0 [(64, 16), (4, 1), (0, 0), (60, 2)],
   tileConfig 1 0 [(65, 16)], tileConfig 1 0 [(64, 17)], tileConfig 1 0 [(64, 0)], tileConfig 1 0 [(0, 16)],
   tileConfig 2 0 [(64, 16)], tileConfig 1 3 [(64, 16)], tileConfig 1 0 [(64, 16)] + 2 ^ 16,
   tileConfig 1 0 [(64, 16)] + 2 ^ 511, 2 ^ 512 - 1]

def tileRows : List String :=
  number "tiles_configures" (tileConfigs.map fun x =>
      (s!"Tiles::configures({hw 512 x})", hh (Tiles.configures (Bits.ofNat 512 x))))
  ++ number "tiles_config" (tileConfigs.map fun x =>
      (s!"Tiles::initial.withConfig({hw 512 x}).config()", hh (Tiles.initial.withConfig (Bits.ofNat 512 x)).config))
  ++ number "tile_fits" ((cross [0, 1, 16, 17] [0, 4, 64, 65]).map fun (rows, bytes) =>
      (s!"Tile({hw 8 rows}, {hw 16 bytes}, Table::const({hw 512 0})).fits()",
        hh (Tile.mk (Bits.ofNat 8 rows) (Bits.ofNat 16 bytes) (Table.const 0#512)).fits))
  ++ number "tile_usable" ((cross [0, 1, 16] [0, 4, 6, 64]).flatMap fun (rows, bytes) =>
      let t := Tile.mk (Bits.ofNat 8 rows) (Bits.ofNat 16 bytes) (Table.const 0#512)
      let h := s!"Tile({hw 8 rows}, {hw 16 bytes}, Table::const({hw 512 0}))"
      [(s!"{h}.usable()", hh t.usable), (s!"{h}.columns()", hh t.columns)])
  ++ number "uintr" (([0, 1, 2, 2 ^ 63] : List Nat).flatMap fun v =>
      [(s!"(Uintr::initial with \{ uittAddr = {hw 64 v} }).maySend()",
          hh { Uintr.initial with uittAddr := Bits.ofNat 64 v }.maySend),
       (s!"(Uintr::initial with \{ uirr = {hw 64 v} }).pending()",
          hh { Uintr.initial with uirr := Bits.ofNat 64 v }.pending)])

def configHeader : String :=
"// Generated by lib/x86/evidence/lean/ConfigStateVectors.lean from the
// upstream Lean model (lib/x86/README.md has the commit). Do not edit:
// regenerate with scripts/lean-import/vectors.sh.
//
// Each theorem states a result the upstream definitions of X86/Config give
// on one input, and is proved of the copy in lib/x86/config by evaluation.
// Every feature is held to its CPUID leaf, register and bit; every quirk to
// its vendor and its choice; every assumption about a profile is asked at
// every choice.

import bool;
import option;
import x86::base::bits;
import x86::config::feature;
import x86::config::chip_result;
import x86::config::choice;
import x86::config::profile;
import x86::config::config;
import x86::config::quirk;
"

def stateHeader : String :=
"// Generated by lib/x86/evidence/lean/ConfigStateVectors.lean from the
// upstream Lean model (lib/x86/README.md has the commit). Do not edit:
// regenerate with scripts/lean-import/vectors.sh.
//
// Each theorem states a result the upstream definitions of X86/State give
// on one input, and is proved of the copy in lib/x86/state by evaluation. A
// register is read from a word and written back, for a word of no bits, of
// all, of each bit alone and of a few nobody chose.

import bool;
import list;
import option;
import pair;
import x86::base::prelude;
import x86::base::bits;
import x86::base::size;
import x86::base::table;
import x86::state::control;
import x86::state::debug;
import x86::state::mxcsr;
import x86::state::x87;
import x86::state::segment;
import x86::state::cet;
import x86::state::fred;
import x86::state::tiles;
import x86::state::uintr;
import x86::state::translation;
import x86::state::regs;
import x86::state::interrupt;
import x86::state::apic;
"

def printSections (header : String) (sections : List (String × List String)) : IO Unit := do
  IO.println header
  for (title, rows) in sections do
    IO.println s!"// {title}"
    for r in rows do IO.println r
    IO.println ""

def main (args : List String) : IO UInt32 := do
  match args with
  | ["config"] =>
    printSections configHeader
      [("Features: the CPUID bit of each.", featureRows), ("Vendors.", configRows),
       ("Policies and profiles.", profileRows), ("Quirks.", quirkRows)]
    return 0
  | ["state"] =>
    printSections stateHeader
      [("Flags and control registers.", controlRows), ("Debug registers.", debugRows),
       ("MXCSR.", mxcsrRows), ("The x87 unit.", x87Rows), ("Selectors and segments.", segmentRows),
       ("CET, FRED and the APIC's entries.", otherRegisterRows),
       ("What exceptions and interrupts report.", exceptionRows),
       ("Accesses and address-space sets.", translationRows), ("APIC destinations and signals.", apicRows),
       ("Tiles and user interrupts.", tileRows), ("Register names.", regsRows)]
    return 0
  | _ =>
    IO.eprintln "usage: ConfigStateVectors.lean (config | state)"
    return 2
