/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CoppersmithUnaryPeeling
public import Wave3GTaggedGeometry

@[expose] public section

namespace Wave3GPeelingRanges

open Coppersmith CoppersmithUnaryPeeling

/-- The one-field ordinary analysis covers each candidate width
and each cutoff in the near-optimal peeling chain. -/
structure Fits (W a ε : ℝ) : Prop where
  kappaLow : 1<kappa_u
  kappaHigh : kappa_u<2
  widthLow : (1/2:ℝ)<W
  cutoffLow : (1/2:ℝ)<a
  cutoffHigh : a≤1
  box : W<2*a
  spectral : (1/2:ℝ)≤15*kappa_u*W-18/kappa_u
  lowerRoom : a/10<1/kappa_u+kappa_u*W
  rate : (1/kappa_u+kappa_u*W)/(3*a)+ε<1

/-- All analytic ranges follow from the actual peeling inequalities
and the near-optimal range of the base. -/
theorem peelingFits {B margin ε : ℝ} {s : PeelingStepR}
    (close : b_copp<B) (Bcap : B≤24/25) (m0 : 0 ≤ margin)
    (eps : ε≤1/10) (incoming : B ≤ s.pLo)
    (valid : PeelingStepValidAt B kappa_u eta_copp margin s) :
    Fits ((s.pHi+B)/2) s.a1 ε ∧ Fits B (B-eta_copp) ε := by
  obtain ⟨pPos,pOrder,_,aLower,aHi,kPos,_,fieldRoom,bulk,source,spectral,_⟩ := valid
  let W := (s.pHi+B)/2
  have BW : B≤W := by dsimp only [W]; linarith only [incoming,pOrder]
  have kLow : 1<kappa_u := by linarith only [kappa_u_bounds.1]
  have kHigh : kappa_u<2 := by linarith only [kappa_u_bounds.2]
  have B0 : (1/2:ℝ)<B := by linarith only [close,b_copp_bounds.1]
  have A0 : (1/2:ℝ)<B-eta_copp := by
    linarith only [close,a_copp_bounds.1,eta_add_a]
  have A1 : (1/2:ℝ)<s.a1 := by linarith only [A0,aLower,m0]
  have a1Bound : s.a1≤1 := by linarith only [aHi,m0,Bcap]
  have a0Bound : B-eta_copp≤1 := by linarith only [A0,aLower,a1Bound,m0]
  have hav : 1/2<1/kappa_u := (lt_div_iff₀ kPos).mpr
    (by linarith only [kappa_u_bounds.2])
  have bulkRate : (1/kappa_u+kappa_u*B)/(3*(B-eta_copp))≤43/50 := by
    linarith only [bulk,fieldRoom,aLower,m0,Bcap]
  have srcRate : (1/kappa_u+kappa_u*W)/(3*s.a1)≤43/50 := by
    have eq : kappa_u*W=kappa_u*(s.pHi+B)/2 := by dsimp only [W]; ring
    rw [eq]
    linarith only [source,fieldRoom,m0,Bcap]
  have srcBox : W<2*s.a1 := by
    have ap : 0<3*s.a1 := by linarith only [A1]
    have Wp : 0<W := by linarith only [BW,B0]
    have fee := (div_le_iff₀ ap).mp srcRate
    have kW := mul_le_mul_of_nonneg_right
      (by linarith only [kappa_u_bounds.1] : (7/5:ℝ)≤kappa_u) Wp.le
    linarith only [fee,kW,hav,A1]
  have bulkBox : B<2*(B-eta_copp) := by linarith only [Bcap,A0]
  have spectralW : (1/2:ℝ)≤15*kappa_u*W-18/kappa_u := by
    have p := mul_le_mul_of_nonneg_left BW (mul_nonneg (by norm_num : (0:ℝ)≤15) kPos.le)
    linarith only [spectral,p]
  have srcRoom : s.a1/10 < 1/kappa_u+kappa_u*W := by
    have Wp : 0<W := by linarith only [B0,BW]
    linarith only [a1Bound,hav,mul_pos kPos Wp]
  have srcFinal : (1/kappa_u+kappa_u*W)/(3*s.a1)+ε<1 := by linarith only [srcRate,eps]
  have hSrc : Fits W s.a1 ε :=
    ⟨kLow,kHigh,B0.trans_le BW,A1,a1Bound,srcBox,spectralW,srcRoom,srcFinal⟩
  exact ⟨hSrc,⟨kLow,kHigh,B0,A0,a0Bound,bulkBox,spectral,
    by linarith only [a0Bound,hav,mul_pos kPos (by linarith only [B0] : 0<B)],
    by linarith only [bulkRate,eps]⟩⟩

end Wave3GPeelingRanges

#print axioms Wave3GPeelingRanges.peelingFits
