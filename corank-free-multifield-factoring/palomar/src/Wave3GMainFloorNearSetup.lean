/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainNearGeometry.
Copyright (c) 2026 Adam Brown.

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Wave3GMainRetimedPairSpectrum
public import Wave3GMainFloorNearScale
public import OriginalMainNearGeometry
import all OriginalMainNearGeometry

@[expose] public section

noncomputable section
namespace Wave3GMainFloorNearSetup

open Filter Real Finset IntegerInputScales FifthOwnRationalPopulation
open OriginalUniformSignedScales OriginalMainCalibration
open OriginalMainNearScale PhysicalCentralRows PhysicalPointTest
open GaussianPair
open scoped Classical Topology

set_option maxHeartbeats 4300000
set_option maxRecDepth 17500

/-- The exact positive near-pair block at a retimed axis. The
saddle, reference, and spectral bounds replace the stock degree and
printed schedule, and the resulting block remains an original
finite-window count. -/
theorem setup (T₀ C ω : ℝ) (P₀ : ℕ) (C0 : 0 ≤ C) (ω0 : 0 < ω) :
    ∀ᶠ N : ℕ in atTop,∀(e e' h k : ℕ) (T τ f : ℝ) (o : Mode e e' ω ω0),
    0 < h → h ≤ N → 0 < k → k ≤ N → 0 < T → 0 < τ → τ ≤ f → f ≤ 1 →
    let R := (N.size:ℝ)
    let X := 8*R^11*T
    let Y := levelY e'
    let d := ref o.ask ⌊X⌋₊ h
    (47/50:ℝ)*H N ≤ Y → Y ≤ workScale N → log (k:ℝ) ≤ 10*Y →
    log ((k:ℝ)/τ) ≤ 10*Y → 13 ≤ ⌊X⌋₊ →
    rootScale N ≤ 10*FixedContentBand.index e' ⌊X⌋₊ o.edge →
    FixedContentBand.index e' ⌊X⌋₊ o.edge ≤ 3*rootScale N →
    (∀ p : ℕ,0 < p → p ≤ 2^e → log (p:ℝ) ≤ 7*Y) → exp (-H N) ≤ d →
    (workScale N+rootScale N*Y)/10 ≤ 15*log X-33*log (((h*k:ℕ):ℝ)/τ)-
      15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) →
    ∀ (Z : Mesh) (c : ℝ) (u h₀ j : ℤ),
    Z.width=f*T → Z.step=((h*k:ℕ):ℝ) → h₀.natAbs=h → h.Coprime u.natAbs →
    |c| ≤ X/2+R*T →
    64 ≤ e' ∧ Nonempty (AllAngleGaussianField.Setup o.ask T₀ C P₀ h k (u-h₀*j) Z c R
      (FifthSourcePositiveRows.allowance R ((D N)^(300000:ℝ)) d)) := by
  filter_upwards [Wave3GMainFloorNearScale.capFromIndices T₀ ω P₀ ω0,rowLengths C C0,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2,geometry,InputDegreeScale.logTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ),timeTop.eventually_ge_atTop 100] with N cap lengthPrice big geo input np Hbig
  intro e e' h k T τ f o hp hN kp kN Tp τp τf f1 R X Y d Ylo Yhi lk ξlog X13 uL uU
    pLog dL spectrum Z c u h₀ j ZW Zstep hEq unit center
  let y : ℕ := 2^e'
  let S := f*T
  let p := PhysicalProgressionMargin.parent (test o.ask)
  let ξ := (k:ℝ)/τ
  let G := 16*R^11*(y:ℝ)*ξ
  let len := length (R*S)
  have ⟨K,z,split,cop,supported⟩ := PhysicalPhases.split h k kp
  have Kp : 0 < K := Nat.pos_of_ne_zero (fun h => kp.ne' (by simpa [h] using split))
  have Kk : K ≤ k := Nat.le_of_dvd kp ⟨z,split⟩
  have hm := Nat.mul_pos hp kp
  have hmK : K ≤ h*k := Kk.trans (Nat.le_mul_of_pos_left k hp)
  have fp := τp.trans_le τf
  have ξp : 0 < ξ := div_pos (Nat.cast_pos.mpr kp) τp
  have Sp : 0 < S := mul_pos fp Tp
  have R2 : 2 ≤ R := Nat.cast_le.mpr big
  have Rp := (by norm_num : (0:ℝ) < 2).trans_le R2
  have Xp : 0 < X := mul_pos (mul_pos (by norm_num) (pow_pos Rp 11)) Tp
  have ST : S ≤ T := mul_le_of_le_one_left Tp.le f1
  have H0 : 0 ≤ H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have Y0 : 0 ≤ Y := (mul_nonneg (by norm_num) H0).trans Ylo
  obtain ⟨one,wide,_,long,discrepancy⟩ := lengthPrice (h*k) p K T τ f Y o.ask hm hmK Tp τp τf f1 Y0 rfl spectrum
  have Gp : 0 < G := by dsimp [G]; positivity
  have Glog : log G ≤ 2048*Y := by
    have logBound : log R ≤ 3*lam N := by
      have input' : 1 ≤ log (N:ℝ) := input
      have up : R ≤ 3*log (N:ℝ) := by dsimp only [R]; linarith only [IntegerInputScales.logSize np,input']
      have z := log_le_log Rp up
      rw [log_mul (by norm_num) (zero_lt_one.trans_le input').ne'] at z
      linarith only [z,geo.2.1,show log (log (N:ℝ)) = lam N from rfl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    have lamH : lam N ≤ H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1)
      (one_le_rpow geo.1 (by norm_num : (0:ℝ) ≤ 1/3))
    have yp : (0:ℝ) < y := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have eq : log (y:ℝ)=Y := rfl
    unfold G
    rw [log_mul (by positivity) ξp.ne',log_mul (by positivity) yp.ne',
      log_mul (by norm_num) (pow_pos Rp 11).ne',log_pow,eq]
    norm_num only [Nat.cast_ofNat]
    linarith only [logBound,lamH,Hbig,Ylo,show log ξ ≤ 10*Y from ξlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
  have Klog := (log_le_log (Nat.cast_pos.mpr Kp) (Nat.cast_le.mpr Kk)).trans lk
  obtain ⟨bits,ready,ceiling⟩ := cap e e' h K ⌊X⌋₊ len G o hp hN Kp (Kk.trans kN)
    X13 Gp Ylo Yhi uL uU pLog dL Glog Klog long
  have X0 : 0 < ⌊X⌋₊ := (by decide : 0 < (13:ℕ)).trans_le X13
  have Slen : S ≤ (len:ℝ) := by
    have a := Nat.le_ceil (2*(R*S))
    have b := mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ) ≤ 2).trans R2) Sp.le
    change S ≤ ((⌈2*(R*S)⌉₊+2:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [a,b,Sp.le]
  have y0 : 0 ≤ (y:ℝ) := Nat.cast_nonneg _
  have budget : 2*(⌊X⌋₊:ℝ)*(y:ℝ)*(K:ℝ)/len ≤ G := by
    have kK : (K:ℝ)/f ≤ ξ := by
      calc
        _ ≤ (k:ℝ)/f := div_le_div_of_nonneg_right (Nat.cast_le.mpr Kk) fp.le
        _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg k) τp τf
    have first := Nat.floor_le Xp.le
    have both := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 2)) y0) (Nat.cast_nonneg K)
    apply (div_le_div_of_nonneg_right both (Nat.cast_nonneg len)).trans
    apply (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Xp.le) y0) (Nat.cast_nonneg K)) Sp Slen).trans
    have eq : 2*X*(y:ℝ)*(K:ℝ)/S=16*R^11*(y:ℝ)*((K:ℝ)/f) := by
      dsimp only [S,X]
      field_simp [Tp.ne',fp.ne']
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left kK (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg Rp.le _)) y0)
  have radius : X ≤ (⌊X⌋₊:ℝ)+1 := (Nat.lt_floor_add_one X).le
  obtain ⟨fit,lo,hi⟩ := FifthSourcePositiveRows.centralFit R2 Sp ST X13 radius
    (center.trans (add_le_add_left (div_le_div_of_nonneg_right radius (by norm_num)) (R*T)))
  have pay₁ := discrepancy (start c (R*S)) ((Nat.cast_le.mpr lo).trans (Nat.floor_le Xp.le))
  have pay₂ := discrepancy (start (-c) (R*S)) ((Nat.cast_le.mpr hi).trans (Nat.floor_le Xp.le))
  have d0 := (exp_pos _).le.trans dL
  have x := mul_le_mul_of_nonneg_left dL (div_nonneg (Nat.cast_nonneg len) (Nat.cast_nonneg (h*k)))
  have y₁ := pay₁.trans (div_le_div_of_nonneg_right x (by norm_num : (0:ℝ) ≤ 2))
  have y₂ := pay₂.trans (div_le_div_of_nonneg_right x (by norm_num : (0:ℝ) ≤ 2))
  have price := centralPrice o.ask C R S c G _ d ((D N)^(300000:ℝ)) Rp.le one d0
    (rpow_nonneg (zero_le_one.trans geo.1) _) hp kp ceiling wide y₁ y₂
  refine ⟨bits,⟨
    { K := K, b := z, X := ⌊X⌋₊, G := G,
      γ := OriginalUniformSignedScales.tilt e' (FixedContentBand.index e' ⌊X⌋₊ o.edge), hp := hp, kp := Kp, mp := hm,
      split := split, cop := cop, supported := supported, size := ?_, positive := X0, fits := ?_,
      budget := ?_, parameters := ?_, unit := FifthSourcePositiveRows.residueUnit hp kp unit hEq,
      price := ?_ }⟩⟩
  · rw [ZW];exact wide
  · rw [ZW];exact fit
  · rw [ZW];exact budget
  · rw [ZW];exact ready
  · rw [GaussianPair.Mesh.scale,ZW,Zstep]
    exact price


end Wave3GMainFloorNearSetup

#print axioms Wave3GMainFloorNearSetup.setup
