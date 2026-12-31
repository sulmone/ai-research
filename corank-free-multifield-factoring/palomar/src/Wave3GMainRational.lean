/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainRoutedRational
import all MainRoutedRational

@[expose] public section

noncomputable section
namespace Wave3GMainRational

open Real Finset FifthIncoming MainRoutedRational MainRoutedPooled
open FifthOwnRationalPopulation (envLower primePrice)
open scoped Classical

structure Gates (M V P y child : ℕ) : Prop where
  fieldLarge : 32 ≤ M
  widthLarge : 32 ≤ V
  widthFits : V^2 ≤ M
  widthPrime : V ≤ 3*M/4
  upperTag : 2*P ≤ 3*M/4
  tagAboveSmooth : y ≤ P
  childAboveTag : child < P
  childUnderWidth : child ≤ V/2

/-- Logarithmic gates for any reached Main field and routed box. -/
theorem gates {M V P y child : ℕ} {W : ℝ} (large : 20000≤W)
    (V0 : 0<V) (P0 : 0<P) (y0 : 0<y)
    (field : W≤log (M:ℝ))
    (widthLower : W/400≤log (V:ℝ)) (widthUpper : log (V:ℝ)≤(9/20:ℝ)*W)
    (tagUpper : log (P:ℝ)≤(7/10:ℝ)*W) (tagAbove : log (y:ℝ)≤log (P:ℝ))
    (childBelow : child<P) (childFits : child≤V/2) :
    Gates M V P y child := by
  have Mp : 0<(M:ℝ) := by
    by_contra! h
    have zero : (M:ℝ)=0 := le_antisymm h (Nat.cast_nonneg M)
    rw [zero,log_zero] at field
    linarith only [field,large]
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr V0
  have Pp : 0<(P:ℝ) := Nat.cast_pos.mpr P0
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr y0
  have log32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  have M32 : 32 ≤ M := by
    exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<32) Mp).mp (by
      linarith only [large,field,log32])
  have V32 : 32 ≤ V := by
    exact_mod_cast (log_le_log_iff (by norm_num : (0:ℝ)<32) Vp).mp (by
      linarith only [large,widthLower,log32])
  have v2 : V^2≤M := by
    have logSq : log ((V:ℝ)^2) ≤ log (M:ℝ) := by
      rw [log_pow]
      norm_num
      linarith only [field,widthUpper,large]
    exact_mod_cast (log_le_log_iff (sq_pos_of_pos Vp) Mp).mp logSq
  have vM : 2*V≤M := (Nat.mul_le_mul_right V (by omega : 2≤V)).trans (by
    simpa only [pow_two,mul_comm] using v2)
  have pM : 4*P≤M := by
    have log4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    have logP : log ((4:ℝ)*P)≤log (M:ℝ) := by
      rw [log_mul (by norm_num) Pp.ne']
      linarith only [large,field,tagUpper,log4]
    exact_mod_cast (log_le_log_iff (mul_pos (by norm_num) Pp) Mp).mp logP
  exact ⟨M32,V32,v2,by omega,by omega,by exact_mod_cast (log_le_log_iff yp Pp).mp tagAbove,
    childBelow,childFits⟩

/-- The pooled rational residual bound uses the actual routed gates
and the height-specific prime estimate. -/
theorem residual (rh : RiemannHypothesis) {q M V P y child : ℕ} [Fact q.Prime]
    (g : Gates M V P y child) (qchild : q ≤ child) (price : primePrice M≤(M:ℝ)/32) :
    residualMean q y M V P ≤
      (4224*log (M:ℝ)*(productEnd M V).size)*sourceReference q y M V P := by
  have qp : 0<q := (Fact.out : q.Prime).pos
  have mp : 0<M := (by decide : 0<32).trans_le g.fieldLarge
  have ml : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by have := g.fieldLarge; omega))
  have ep : 0<envSize M :=
    (div_pos (sq_pos_of_pos (Nat.cast_pos.mpr mp)) (mul_pos (by norm_num) ml)).trans_le
      (envLower rh g.fieldLarge price)
  have kp : (0:ℝ)<((3*M/4:ℕ):ℝ) := Nat.cast_pos.mpr (by have := g.fieldLarge; omega)
  let A := ∑ Q∈fieldPrimes M, ∑ t∈allowedLabels q M Q, (sourceResidualValue q y M V P Q t)^2
  have energy := pooledResidual mp g.tagAboveSmooth
    (qchild.trans g.childUnderWidth) ((qchild.trans_lt g.childAboveTag).le) g.widthPrime g.upperTag
  change (((3*M/4:ℕ):ℝ)*A)≤sourceResidualPrice q y M V P at energy
  calc
    residualMean q y M V P =
        (((3*M/4:ℕ):ℝ)*A)/(((3*M/4:ℕ):ℝ)*envSize M*q) := by
      unfold residualMean
      change A/(envSize M*q)=_
      field_simp [kp.ne',ep.ne',(Nat.cast_ne_zero.mpr qp.ne' : (q:ℝ)≠0)]
    _ ≤ sourceResidualPrice q y M V P/(((3*M/4:ℕ):ℝ)*envSize M*q) :=
      div_le_div_of_nonneg_right energy (mul_nonneg (mul_nonneg kp.le ep.le) (Nat.cast_nonneg _))
    _ ≤ _ := finiteResidual rh qp g.fieldLarge price g.widthFits

end Wave3GMainRational

#print axioms Wave3GMainRational.gates
#print axioms Wave3GMainRational.residual
