/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideReachedCleanDebitCm
public import AuxiliaryRawRank
import all AuxiliaryRawRank
import all WideReachedGateCm

@[expose] public section

/-! Exact population inclusions and rank padding for the wide gate. -/
noncomputable section
namespace WideReachedQuotaGeometryCm

open Finset FifthIncoming
open FieldIncidences (Point)
open AuxiliaryExecutedFrame (Mode)
open BitAuxiliaryNumberSchedule (Frame)
open RelaxedDispatchCm (Mount)
open WideReachedGateCm (ordinaryPoints rationalPoints admissibleMode)
open WideReachedTrialLawCm (domain)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

variable {N : ℕ}

theorem ordinary_subset (c : Mount N) (R : Frame) (m : Mode)
    (prime : m.prime.Prime) (ad : admissibleMode c.field.Q c.field.r m) :
    ordinaryPoints c R m⊆rationalPoints c R m := by
  cases m with
  | source p =>
    intro v hv
    exact (mem_filter.mp (mem_filter.mp hv).1).1
  | internal q s =>
    let _ : Fact q.Prime := ⟨prime⟩
    intro v hv
    obtain ⟨parents,slope⟩ := mem_filter.mp hv
    obtain ⟨mem,unit,_,_⟩ := mem_filter.mp parents
    exact (AuxiliaryActualIncidence.pointIff s ad v).mpr ⟨mem,unit,slope⟩

theorem rational_subset (c : Mount N) (R : Frame) (m : Mode)
    (prime : m.prime.Prime) (hQ : c.field.Q∈fieldPrimes c.field.S.height)
    (hr : c.field.r∈offsets c.field.S.height) (bigQ : m.prime<c.field.Q) :
    rationalPoints c R m⊆domain c R m := by
  cases m with
  | source p =>
    let _ : Fact p.Prime := ⟨prime⟩
    exact AuxiliaryRawRank.sourceSubset hQ hr bigQ
  | internal q s =>
    let _ : Fact q.Prime := ⟨prime⟩
    exact AuxiliaryRawRank.internalSubset s hQ hr

theorem denominator (c : Mount N) (R : Frame) (m : Mode)
    (prime : m.prime.Prime) (ad : admissibleMode c.field.Q c.field.r m)
    (gap : R.child≤R.width/2) :
    ∀ v∈ordinaryPoints c R m,v.2.Prime ∧ R.child<v.2 := by
  have frame := ordinary_subset c R m prime ad
  intro v hv
  have member {p q : ℕ} {s : ZMod q}
      (h : v∈AuxiliaryTaggedPoints.points q p c.rational c.field.S.height R.width c.field.Q c.field.r s) :
      v.2.Prime ∧ R.child<v.2 := by
    have b := mem_of_mem_erase (mem_of_mem_erase (mem_product.mp (mem_filter.mp h).1).2)
    exact ⟨(denominatorData b).1,gap.trans_lt (denominatorData b).2.1⟩
  cases m with
  | source p => exact member (frame hv)
  | internal q s => exact member (frame hv)

theorem padded (c : Mount N) (R : Frame) (m : Mode)
    (prime : m.prime.Prime) (hQ : c.field.Q∈fieldPrimes c.field.S.height)
    (hr : c.field.r∈offsets c.field.S.height) (bigQ : m.prime<c.field.Q)
    (nonempty : (rationalPoints c R m).Nonempty) :
    (FifthOwnRawSearch.rankSpace (domain c R m).card:ℝ)≤
      4*((R.width:ℝ)^2/((m.tag:ℝ)*m.parent))+2 := by
  obtain ⟨v,hv⟩ := nonempty
  have raw := rational_subset c R m prime hQ hr bigQ hv
  have primitive {p q : ℕ} {s : ZMod q} (pp : 0<p)
      (hv : v∈AuxiliaryTaggedPoints.points q p c.rational c.field.S.height R.width c.field.Q c.field.r s) :
      v.1.Coprime v.2 :=
    (mem_filter.mp (AuxiliaryTaggedPoints.physical s pp hQ hr hv)).2.2.2.2.2.1
  have real (q : ℕ) (bound : FifthOwnRawSearch.rankSpace (domain c R m).card≤4*(R.width^2/q)+2) :
      (FifthOwnRawSearch.rankSpace (domain c R m).card:ℝ)≤4*((R.width:ℝ)^2/q)+2 := by
    have t : (FifthOwnRawSearch.rankSpace (domain c R m).card:ℝ)≤4*((R.width^2/q:ℕ):ℝ)+2 := by
      exact_mod_cast bound
    have r : ((R.width^2/q:ℕ):ℝ)≤(R.width:ℝ)^2/q := by
      simpa only [Nat.cast_pow] using (Nat.cast_div_le : ((R.width^2/q:ℕ):ℝ)≤((R.width^2:ℕ):ℝ)/q)
    linarith only [t,r]
  cases m with
  | source p =>
    have cap := real p (AuxiliaryRawRank.rankBound prime.pos _ raw (primitive prime.pos hv))
    simpa only [Mode.tag,Mode.parent,Nat.cast_one,mul_one] using cap
  | internal q s =>
    have cap := real q (AuxiliaryRawRank.rankBound prime.pos s raw (primitive (by decide) hv))
    simpa only [Mode.tag,Mode.parent,Nat.cast_one,one_mul] using cap

end WideReachedQuotaGeometryCm

#print axioms WideReachedQuotaGeometryCm.ordinary_subset
#print axioms WideReachedQuotaGeometryCm.padded
