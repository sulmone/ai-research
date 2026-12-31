/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedIncidence
public import Wave3GMainRetimedUnmarkedPair

@[expose] public section

/-! The actual source strip, and its marked pooled version, fit the
native point and pair charts without changing evaluation coordinates. -/
noncomputable section
namespace MainTenSourcePointBridgeCm

open Finset FifthIncoming FifthIncomingPublic FifthChildAlgebra
open FifthOwnRationalPopulation (points physical_iff)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 5300000

private theorem smooth_product {y p k : ℕ} (pp : p.Prime) (sm : SmoothIntervals.smooth y k) :
    SmoothIntervals.smooth (max p y) (p*k) := by
  apply Nat.mem_smoothNumbers'.mpr
  intro l lp ld
  rcases lp.dvd_mul.mp ld with only | part
  · rw [(Nat.prime_dvd_prime_iff_eq lp pp).mp only]
    exact Nat.lt_succ_of_le (le_max_left _ _)
  · exact (Nat.mem_smoothNumbers'.mp sm l lp part).trans_le (Nat.succ_le_succ (le_max_right _ _))

theorem unmarked {y M V p Q r : ℕ} (pp : p.Prime) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    {v : ℕ×ℕ} (hv : v∈points y M V p Q r) :
    PointData 1 (max p y) M V Q r (0:ZMod 1) v := by
  obtain ⟨vp,vs,prim,den,k,kp,sm,lo,hi,eq⟩ := (physical_iff pp.pos hQ hr).mp hv
  have eqHeight : r*v.2-Q*v.1=p*k := by rw [←eq,Nat.add_sub_cancel_left]
  have canonical : v∈childBox 1 (max p y) M V Q r (0:ZMod 1) := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (vs.trans_le (denominatorLe den)),den⟩,?_,?_,?_,?_,prim,?_⟩
    · exact Nat.sub_pos_iff_lt.mp (eqHeight.symm ▸ Nat.mul_pos pp.pos kp)
    · rw [eqHeight]
      exact lo
    · rw [eqHeight]
      exact hi
    · rw [eqHeight]
      exact smooth_product pp sm
    · exact Subsingleton.elim _ _
  exact pointData (0:ZMod 1) hQ hr canonical

theorem marked {q y M V P Q r : ℕ} (s : ZMod q) (hQ : Q∈fieldPrimes M) (hr : r∈offsets M)
    {v : ℕ×ℕ} (hv : v∈sourcePoints q y M V P Q r s) :
    PointData q (max (2*P) y) M V Q r s v := by
  obtain ⟨vp,below,prim,angle,den,root⟩ := sourcePointGeometry s hQ hr hv
  obtain ⟨_,pop,_,_⟩ := mem_filter.mp hv
  have hPop : r*v.2-Q*v.1∈pooledNumerators q y M V P := by
    simpa only [PhysicalRationalHistogram.numerator,Nat.div_one] using pop
  obtain ⟨p,hp,nt⟩ := mem_biUnion.mp hPop
  obtain ⟨k,hk,eq⟩ := mem_image.mp nt
  obtain ⟨prime,_,cap⟩ := sourcePrimeData hp
  obtain ⟨kp,lo,hi,sm,_⟩ := tagData prime.pos hk
  have broad : SmoothIntervals.smooth (max (2*P) y) (p*k) := by
    have span := smooth_product prime sm
    apply Nat.mem_smoothNumbers'.mpr
    intro l lp ld
    exact (Nat.mem_smoothNumbers'.mp span l lp ld).trans_le (Nat.succ_le_succ (max_le_max_right _ cap))
  have canonical : v∈childBox q (max (2*P) y) M V Q r s := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (below.trans_le (denominatorLe den)),den⟩,?_,?_,?_,?_,prim,root⟩
    · exact Nat.sub_pos_iff_lt.mp (eq ▸ Nat.mul_pos prime.pos kp)
    · rw [←eq]
      exact lo
    · rw [←eq]
      exact hi
    · rw [←eq]
      exact broad
  exact pointData s hQ hr canonical

end MainTenSourcePointBridgeCm

#print axioms MainTenSourcePointBridgeCm.unmarked
#print axioms MainTenSourcePointBridgeCm.marked
