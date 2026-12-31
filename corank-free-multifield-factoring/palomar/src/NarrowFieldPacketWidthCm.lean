/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowSizedPlannerBudgetCm
import all CompactSourceTemplateCm
import all ScheduledPrivateTraceCm

@[expose] public section

/-! The physical packet carries only its own field closure and numeric
window. The complete retained archive and compact book do not enter
this emitted record. -/
noncomputable section
namespace NarrowFieldPacketWidthCm

open Filter BitTape BitXCode BitYBackend
open TreeIO (width tape)
open CompactSourceTemplateCm (Field room)

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 4200000

private theorem residue_bits {p : ℕ} (positive : 0<p) (s : ZMod p) :
    (RetainedColumnCodes.residue p s).size ≤ p.size := by
  cases p with
  | zero=>omega
  | succ p=>exact Nat.size_le_size (ZMod.val_lt s).le

def packetRoom (i : ℕ) (a : Field) := 200*(room a+i.size+width a.code+1)

theorem packet (i : ℕ) (a : Field) (positive : 0<a.window.prime) :
    width (CompactIndexedArchivePlanCm.packet i a) ≤ packetRoom i a := by
  have ordinal := Genus.width_num i
  have prime := Genus.width_num a.window.prime
  have height := Genus.width_num a.window.height
  have sourceWidth := Genus.width_num a.window.sourceSpan
  have bulkWidth := Genus.width_num a.window.bulkSpan
  have Q := Genus.width_num a.Q
  have r := Genus.width_num a.r
  have N := Genus.width_num a.N
  have d := Genus.width_num (a.n+2)
  have degree : (a.n+2).size ≤ a.n.size+3 := by
    have h := BitYArithmetic.size_add a.n 2
    have two : (2:ℕ).size=2 := by decide
    omega
  have rational := Genus.width_num a.window.rational
  have lower := Genus.width_num a.window.lower
  have upper := Genus.width_num a.window.upper
  have base := Genus.width_num a.window.base
  have slope := Genus.width_num (CompactSourceTemplateCm.slope a)
  have slopeSize : (CompactSourceTemplateCm.slope a).size ≤ a.window.prime.size := residue_bits positive _
  have flag (v : Bool) : width (.bit v)≤3 := by cases v <;> decide
  have zero : width (num 0)≤1 := by decide
  have bad : width (integer (0:ℤ))≤5 := by decide
  unfold CompactIndexedArchivePlanCm.packet CompactIndexedArchivePlanCm.frame CompactSourceTemplateCm.frame
    CompactSourceTemplateCm.strip CompactSourceTemplateCm.params BitYSource.Point.params BitYPublic.Floor.Strip.tree
    BandLowerDependenciesCm.bounds packetRoom room CompactSourceTemplateCm.Window.width
  simp only [T.right,Bool.false_eq_true,↓reduceIte,TreeIO.pair_width,TreeIO.nil_width]
  have fast := flag a.window.fast
  have live := flag true
  omega

theorem emitted_rate {X : ℕ → Type} (ordinal : Cost X) (field : ∀ N,X N→Field)
    (numeric : Rate 0 (fun N x=>room (field N x)))
    (index : Rate 0 (fun N x=>(ordinal N x).size))
    (closure : Rate 0 (fun N x=>width (field N x).code))
    (positive : ∀ᶠ N : ℕ in atTop,∀ x,0<(field N x).window.prime) :
    Rate 0 (fun N x=>(tape (CompactIndexedArchivePlanCm.packet (ordinal N x) (field N x))).length) := by
  have majorant := (Rate.c 200).left (((numeric.add index).add closure).add (Rate.c 1))
  exact majorant.mono (positive.mono fun N valid x=>by
    rw [TreeIO.tape_len]
    exact packet (ordinal N x) (field N x) (valid x))

end NarrowFieldPacketWidthCm

#print axioms NarrowFieldPacketWidthCm.packet
#print axioms NarrowFieldPacketWidthCm.emitted_rate
