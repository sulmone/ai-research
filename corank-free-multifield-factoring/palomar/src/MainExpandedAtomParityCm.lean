module

public import MainTerminalCharacterCm
public import PhysicalSignedPeelingCm
public import BitYReconstructArith
import all BitYReconstructArith
import all MainTerminalSurveyFormatCm

public section

/-! The signed exponent controls the contribution of the actual stamped
point. The compact probe book is read at the stamped field occurrence. -/
noncomputable section
namespace MainExpandedAtomParityCm

open BitTape BitXCode BitYCost
open BitTape.TreeIO (state frame)
open NativeMixedLedger (FieldSlot slotID)
open MainTerminalCharacterCm (Source)
open MainTerminalSurveyFormatCm (request)
open Wave3GCRTParityLabels (Column code isAlgebraic)
open SparseParityRuns (Entry)
open PhysicalSignedPeelingCm (StampedAtom atomTree)
open BitYReconstruct (absInt abs_int)
open BitYPre (mod_apply)

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

structure Input where
  source : Source
  atom : StampedAtom
  exponent : ℤ
  sameField : atom.field = slotID source.field

@[expose] def signedAtom (x : Input) : T := .pair (atomTree x.atom) (integer x.exponent)

@[expose] def key (x : Input) : MainTerminalSurveyFormatCm.Key := ⟨x.atom.field, x.atom.atom.parent, 0⟩

@[expose] def reader (x : Input) : MainTerminalCharacterCm.Input :=
  ⟨{x.source with key := key x, sameField := x.sameField}, [x.atom.atom]⟩

@[expose] def other (x : Input) : List (Entry Column) :=
  (request (MainTerminalCharacterCm.formatted (reader x))).other

@[expose] def flags (x : Input) : List (Entry Column) :=
  if x.exponent.natAbs % 2 = 0 then [] else other x

@[expose] def input (x : Input) : T :=
  .pair (signedAtom x) (.pair x.source.book (num x.source.count))

@[expose] def output (x : Input) : T :=
  .pair (signedAtom x) (BitYFlag.pack code (flags x))

theorem sign_parity (e : ℤ) : e.natAbs % 2 = 0 ↔ (e : ZMod 2) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ←Nat.dvd_iff_mod_eq_zero]
  exact (Int.natAbs_dvd_natAbs (a:=2) (b:=e))

theorem exact_weight (x : Input) (c : Column) :
    SparseParityRuns.weight code c (flags x) =
      (x.exponent : ZMod 2) * SparseParityRuns.weight code c (other x) := by
  by_cases zero : x.exponent.natAbs % 2 = 0
  · rw [flags, ite_eq_left zero, (sign_parity _).mp zero]
    simp [SparseParityRuns.weight]
  · have live := fun z => zero ((sign_parity _).mpr z)
    have one : (x.exponent : ZMod 2) = 1 :=
      (BitYSparseCode.bits_cases (x.exponent : ZMod 2)).resolve_left live
    rw [flags, ite_eq_right zero, one, one_mul]

theorem only {x : Input} {e : Entry Column} (hit : e ∈ flags x) : isAlgebraic e.1 := by
  unfold flags at hit
  split at hit
  · exact (List.not_mem_nil hit).elim
  · exact MainTerminalCharacterCm.other_only (reader x) hit

theorem main_field (x : Input) (main : x.source.field = none) : x.atom.field = 0 := by
  rw [x.sameField, main]
  rfl

private def probeFlags : T :=
  let stamped := T.arg.fst.fst
  let a := stamped.snd.snd
  let k := stamped.fst.mk (a.fst.mk (.literal (num 0)))
  let word := a.mk (.literal .nil)
  let model := k.mk (word.mk T.arg.snd)
  let probed := T.app (.literal MainTerminalCharacterCm.program) model
  let formatted := T.app (.literal MainTerminalSurveyFormatCm.program) probed
  formatted.snd.snd.snd

private def body : T :=
  let signed := T.arg.fst
  let active := T.app (.app modCode (absInt signed.snd)) (.literal (num 2))
  let flags := T.branch active (.literal .nil) probeFlags
  (signed.mk flags).mk (.literal (.bit true))

def program : T := .pair body .nil

@[expose] def steps (x : Input) : ℕ :=
  MainTerminalCharacterCm.visits (reader x) +
    MainTerminalSurveyFormatCm.visits (MainTerminalCharacterCm.formatted (reader x)) +
    15*x.exponent.natAbs.size + BitYArithmetic.divCost x.exponent.natAbs 2 + 140

theorem counted (x : Input) :
    Call program (input x) (.pair (output x) (.bit true)) (steps x) := by
  apply Call.body
  let ρ := frame body (input x) .nil
  have v : Within .arg ρ (input x) 2 := .arg
  have a := v.left.left.right.right
  have raw := v.left.left.left.mk (a.left.mk (Within.literal (y:=num 0)))
  have word := a.mk (Within.literal (y:=T.nil))
  have called := (MainTerminalCharacterCm.counted (reader x)).run Within.literal (raw.mk (word.mk v.right))
  have projected := (MainTerminalSurveyFormatCm.counted (MainTerminalCharacterCm.formatted (reader x))).run
    Within.literal called
  have mod := mod_apply (abs_int v.left.right) (Within.literal (y:=num 2))
  by_cases zero : x.exponent.natAbs % 2 = 0
  · rw [zero,num_zero] at mod
    have parity := mod.no (Within.literal (y:=T.nil)) (b:=probeFlags)
    have out : output x = .pair (signedAtom x) .nil := by
      rw [output, flags, ite_eq_left zero]
      rfl
    rw [out]
    exact ((v.left.mk parity).mk Within.literal).mono (show _ ≤ steps x by unfold steps; omega)
  · have pos : 0 < x.exponent.natAbs % 2 := Nat.pos_of_ne_zero zero
    have parity := mod.positive pos projected.right.right.right (a:=T.literal .nil)
    have out : output x = .pair (signedAtom x) (BitYFlag.pack code (other x)) := by
      rw [output, flags, ite_eq_right zero]
    rw [out]
    exact ((v.left.mk parity).mk Within.literal).mono (show _ ≤ steps x by unfold steps; omega)

def block := TreeIO.body program

theorem run (x : Input) :
    block.Exec (state (input x) true) (state (output x) true)
      (TreeIO.bill program (input x) (output x) true (steps x)) :=
  TreeIO.one (counted x)

end MainExpandedAtomParityCm

#print axioms MainExpandedAtomParityCm.run
#print axioms MainExpandedAtomParityCm.exact_weight
