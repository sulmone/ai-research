/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainRetimedRefCompare
public import Wave3GMainRetimedPairAt
public import Batteries.Tactic.OpenPrivate
import all Wave3GMainRetimedPairAt

@[expose] public section

/-! A single envelope for the scalar references on the same marked
Main strip, using the compared physical axes. -/
noncomputable section
namespace MainMarkedDensityEnvelopeCm

open Filter Finset Real IntegerInputScales FifthIncoming FifthChildAlgebra
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open OriginalMainCalibration OriginalUniformSignedScales PhysicalPointTest
open Wave3GMainRetimedIdealPair (AxisBounds)
open Wave3GPrivateTenMainInputs (δ degree sigma sigma_pos)
open Wave3GMainRetimedSite (siteOf radius)
open private scalarRef from Wave3GMainRetimedPairAt
open scoped Classical Topology

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 6900000

theorem envelope (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) :
    ∀ᶠ N : ℕ in atTop, ∀ (B : ℚ) {n q y M V Q r : ℕ} (e e' : ℕ), n+2=degree N → 0<q →
      Q∈fieldPrimes M → r∈offsets M → ∀ s : ZMod q, 64≤N.size →
    let S := childBox q y M V Q r s
    let o : Mode e e' 1 zero_lt_one := .ordinary
    let h := fun v => (FifthSourceUnit.step Q r v).natAbs
    let X := fun v => radius B N n q (h v) v
    let d := fun v => ref o.ask ⌊X v⌋₊ (h v)
    (24/25:ℝ)*H N≤levelY e' → levelY e'≤workScale N → S.Nonempty →
    (∀ v∈S, h v≤N ∧ 2≤X v ∧ AxisBounds N e e' (X v)) →
    ∃ density : ℝ, 0<density ∧ (∀ v∈S,d v≤density) ∧
      (S.card:ℝ)*density≤AuxiliaryOuterBand.factor 1*(∑v∈S,d v) := by
  have dp : 0<δ := by norm_num [δ,TenScreenSchedule.delta_10]
  filter_upwards [Wave3GMainRetimedRefCompare.compare rh grh 1 zero_lt_one,
    (ActualFieldDegree.scale dp).1.eventually (Iio_mem_nhds (show δ<1 by norm_num [δ,TenScreenSchedule.delta_10])),
    scaleTop.eventually_ge_atTop 1,timeTop.eventually_gt_atTop 0] with N compare dim scale Hp
  intro B n q y M V Q r e e' deg qp hQ hr s big S o h X d YL YH nonempty all
  have data (v : ℕ×ℕ) (hv : v∈S) : PointData q y M V Q r s v := pointData s hQ hr hv
  have first := nonempty
  obtain ⟨v₀,hv₀⟩ := first
  have Mp : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have Vp : 0<V := (Nat.zero_le _).trans_lt ((data v₀ hv₀).below.trans_le (siteOf (data v₀ hv₀)).right)
  let c := 8*(N.size:ℝ)^11*(sigma N B:ℝ)/(q:ℝ)
  have j0 : (0:ℝ)<N.size := Nat.cast_pos.mpr ((by decide : 0<64).trans_le big)
  have σ0 : (0:ℝ)<sigma N B := Nat.cast_pos.mpr (sigma_pos B big)
  have cp : 0<c := div_pos (mul_pos (mul_pos (by norm_num) (pow_pos j0 _)) σ0) (Nat.cast_pos.mpr qp)
  have rp : 0<rootScale N := by linarith only [scale]
  have du : ((n+2:ℕ):ℝ)≤2048*rootScale N := by
    rw [deg]
    have d := ((div_lt_iff₀ rp).mp dim).le
    change (degree N:ℝ)≤1*rootScale N at d
    linarith only [d,rp.le]
  have pair (v w : ℕ×ℕ) (hv : v∈S) (hw : w∈S) : d w≤AuxiliaryOuterBand.factor 1*d v := by
    let a := siteOf (data v hv)
    let b := siteOf (data w hw)
    obtain ⟨hN,a2,ax⟩ := all v hv
    obtain ⟨_,b2,bx⟩ := all w hw
    exact compare (n+2) e e' c a b o Mp Vp (by omega) du cp hN YL YH a2 b2 ax bx
  obtain ⟨v,best,maximal⟩ := Finset.exists_max_image S d nonempty
  have positive : 0<d v := by
    have near := (all v best).2.1
    have X0 : 0<X v := (by norm_num : (0:ℝ)<2).trans_le near
    have result := (all v best).2.2.cropped ⌊X v⌋₊ 1 (by decide) (Nat.pow_pos (by decide))
    have pow : 1≤(((2^e':ℕ):ℝ)^(256:ℝ)) :=
      one_le_rpow (Nat.one_le_cast.mpr (Nat.pow_pos (by decide))) (by norm_num)
    have enough : X v/(2*(((2^e':ℕ):ℝ)^(256:ℝ)))≤(⌊X v⌋₊:ℝ) :=
      (div_le_div_of_nonneg_left X0.le (by norm_num : (0:ℝ)<2) (by linarith only [pow])).trans
        (by linarith only [near,Nat.lt_floor_add_one (X v)])
    exact (exp_pos _).trans_le (result enough (Nat.floor_le X0.le)).2.2.2.2
  refine ⟨d v,positive,maximal,?_⟩
  have pay := sum_le_sum (s:=S) (fun w hw => pair w v hw best)
  simpa only [sum_const,nsmul_eq_mul,←mul_sum] using pay

end MainMarkedDensityEnvelopeCm

#print axioms MainMarkedDensityEnvelopeCm.envelope
