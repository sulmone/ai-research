/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainSourceCountMasksCm
public import CofinalMainUnionMaskPriceCm
public import CofinalMainPoolAdmissionCm
public import ReachedTenArrayCleanCm

@[expose] public section

/-! Take the union of the two literal unmarked source exceptions and
child erasure on the finite word read by the physical Main address slot. -/
noncomputable section
namespace CofinalMainCleanMaskCm

open Filter Finset Real FiniteExpectation IntegerInputScales
open FifthIncoming (envSize)
open CofinalMainPoolAdmissionCm (field onWord)
open CofinalIdealGenusFloorCm (uniformWords)
open CofinalMainSourceCountMasksCm (address countTail harmonic)
open CofinalMainUnionMaskPriceCm (together)
open Wave3GPrivateTenMainInputs (law degree fieldHeight)
open Wave3GPrivateTenBoxes (Bin)
open Wave3GPrivateTenMask (Mask)
open Wave3GPrivateTenReachedErasure (band harmonicBudget scarce)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 37500
set_option maxHeartbeats 8100000

theorem small_bands :
    ∀ᶠ N : ℕ in atTop,(Fintype.card (Bin N):ℝ)≤4*(D N)^2 := by
  filter_upwards [CofinalTenBandErasureSumCm.count,IntegerInputScales.geometry,
    eventually_gt_atTop (0:ℕ)] with N bins geo pos
  have d := zero_lt_one.trans_le geo.1
  have logId : log (N:ℝ)=D N*lam N :=
    (div_mul_cancel₀ _ (zero_lt_one.trans_le geo.2.1).ne').symm
  have size : (N.size:ℝ)+1≤4*(D N)^2 := by
    nlinarith only [logSize pos,logId,mul_le_mul_of_nonneg_left geo.2.2.2.2 d.le,
      one_le_pow₀ (n:=2) geo.1]
  exact (by exact_mod_cast bins : (Fintype.card (Bin N):ℝ)≤(N.size:ℝ)+1).trans size

theorem clean (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (threshold : ℝ) (positive : 0<threshold) :
    ∀ᶠ N : ℕ in atTop,Odd N → MainPrivateGenusLimit.Rough N →
      ∀ [NeZero N] (n fields fuel : ℕ) (B : ℚ) (large : 64 ≤ N.size) (dn : n+2=degree N)
        (dim : n+2 ≤ N.size) (fieldFit : 4 ≤ fieldHeight N)
        (env : 0<envSize (fieldHeight N)) {b : Polynomial (ZMod 2)}
        (family : FifthIncomingPublic.BaseFamily N n (fieldHeight N) b)
        (erasure : PhysicalRootedLaw.Tape→Mask N) (lost : PhysicalRootedLaw.Tape→Bin N→ℕ→ℕ) (τ : Bin N→ℕ→ℝ),
      let L := law N B large env
      (field N n fields B).depth ≤ fuel →
      (∀ (i : Bin N) p,p∈band i → L.prob (fun z=>address B z i p) ≤ (D N)^(-8*IntegerInputScales.B N)) →
      (∀ (i : Bin N) p,p∈band i → L.prob (fun z=>countTail B family z i p) ≤ (D N)^(-6*IntegerInputScales.B N)) →
      (∀ (i : Bin N) p,p∈band i → 0<τ i p) →
      (∀ z∈L.support,∀ (i : Bin N) p,p∈band i → erasure z i p → threshold*τ i p ≤ lost z i p) →
      (∀ i : Bin N,L.mean (fun z=>∑ p∈band i,(lost z i p:ℝ)/(((band i).card:ℝ)*τ i p))≤
        (D N)^(-IntegerInputScales.B N)) →
      (1/2:ℝ)≤(uniformWords fuel).prob (fun w=>
        ¬scarce (onWord (n:=n) (fields:=fields) B (together (address B) (together (countTail B family) erasure)) (List.ofFn w))) := by
  let C := 8+threshold⁻¹*4
  have cp : 0≤2*C := by unfold C; positivity
  let cg := Link1AcceptedClosure.production_character_grh grh
  filter_upwards [small_bands,CofinalTenBandErasureSumCm.total,
    ReachedTenArrayCleanCm.clean_of_erasure rh cg (2*C) 2 cp,
    IntegerInputScales.geometry,IntegerInputScales.schedule 2,
    CofinalMainPoolAdmissionCm.priced rh grh] with N count total priced geo schedule pooled
  intro odd rough nz n fields fuel B large dn dim fieldFit env b family erasure lost τ L fits addr tail pos captured each
  let combined := together (address B) (together (countTail B family) erasure)
  have d := zero_lt_one.trans_le geo.1
  have asc (k : ℝ) (hk : 1 ≤ k) :
      (Fintype.card (Bin N):ℝ)*(D N)^(-k*IntegerInputScales.B N)≤
        4*(D N)^(2-IntegerInputScales.B N) := by
    have expLe : -k*IntegerInputScales.B N≤ -IntegerInputScales.B N := by
      have b0 : 0 ≤ IntegerInputScales.B N := zero_le_one.trans schedule.2.2.2.2.1
      nlinarith only [mul_nonneg (sub_nonneg.mpr hk) b0]
    calc
      _ ≤ (4*(D N)^2)*(D N)^(-IntegerInputScales.B N) :=
        mul_le_mul count (rpow_le_rpow_of_exponent_le geo.1 expLe) (rpow_nonneg d.le _) (by positivity)
      _ = _ := by rw [mul_assoc,←Real.rpow_natCast,←Real.rpow_add d,←sub_eq_add_neg]; norm_num
  have a := (harmonic L (address B) _ (rpow_nonneg d.le _) addr).trans (asc 8 (by norm_num))
  have t := (harmonic L (countTail B family) _ (rpow_nonneg d.le _) tail).trans (asc 6 (by norm_num))
  have g := CofinalMainUnionMaskPriceCm.erased L erasure (address B) (countTail B family)
      lost τ threshold positive pos captured
  have small : harmonicBudget L combined ≤ C*(D N)^(2-IntegerInputScales.B N) := by
    refine g.trans ((add_le_add (add_le_add a t)
      (mul_le_mul_of_nonneg_left (total L lost τ each) (inv_nonneg.mpr positive.le))).trans_eq ?_)
    unfold C
    ring
  have transfer := pooled B n fields fuel large env combined odd rough fieldFit dn dim fits
  have paid := transfer.trans (mul_le_mul_of_nonneg_left small (by norm_num))
  exact priced odd _ (uniformWords fuel) _ (paid.trans_eq (by ring))

end CofinalMainCleanMaskCm

#print axioms CofinalMainCleanMaskCm.small_bands
#print axioms CofinalMainCleanMaskCm.clean
