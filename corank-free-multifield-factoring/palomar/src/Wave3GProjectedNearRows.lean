/- SPDX-License-Identifier: MIT
Brown's PhysicalPairedPositive, adapted for the smaller positive cutoff.

MIT License

Copyright (c) 2026 Adam Brown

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

public import Wave3GPositiveRows
public import OriginalMainProxyRadial
import all OriginalMainProxyRadial

@[expose] public section

noncomputable section
namespace Wave3GProjectedNearRows

open Real Filter Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale)
open OriginalMainNearScale OriginalMainCalibration
open GaussianPair GaussianSlice GaussianFibres PhysicalCentralRows PhysicalPointTest
open scoped Classical Topology
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

/-- Uniform positive smooth-score count on a physical projected row.
This includes the thinner conditional row at an arbitrarily small
angle once the stated determinant price holds. -/
theorem row (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∀ᶠ N : ℕ in atTop,∀ (h k e : ℕ) (T τ f c : ℝ) (v : ℤ) (Z : Mesh),
    0<h → h≤N → 0<k → k≤N → 0<T → 0<τ → τ≤f → f≤1 →
    h.Coprime v.natAbs → Z.width=f*T → Z.step=((h*k:ℕ):ℝ) → Z.origin=v →
    let R := (N.size:ℝ)
    let X := 8*R^11*T
    let Y := levelY e
    let u := FixedContentBand.index e ⌊X⌋₊ 1
    let d := ref (.ordinary (e:=e)) ⌊X⌋₊ h
    13≤⌊X⌋₊ → (1/2:ℝ)*H N≤Y → 2*Y≤workScale N → exp (-H N)≤d →
    rootScale N≤10*u → u≤3*rootScale N →
    log (k:ℝ)≤10*Y → log ((k:ℝ)/τ)≤32*Y →
    |c|≤X/2+R*T →
    (workScale N+rootScale N*Y)/10≤15*log X-33*log (((h*k:ℕ):ℝ)/τ) →
    ∑i∈Z.central c R,(test (.ordinary (e:=e))).read (physical v (h*k) i).natAbs≤
      Z.scale*FifthSourcePositiveRows.allowance R ((D N)^(300000:ℝ)) d := by
  obtain ⟨T₀,C,P₀,C0,central⟩ := AllAngleGaussianField.central rh grh
  filter_upwards [Wave3GPositiveRows.capFromIndices T₀ 1 P₀ zero_lt_one,
    rowLengths C C0,OriginalMainProxyRadial.sizePrice,IntegerInputScales.schedule 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 2,geometry] with N cap width bsize sched big geo
  intro h k e T τ f c v Z hp hN kp kN Tp τp τf f1 unit ZW Zstep Zo R X Y u d
    X13 Ylo Yhi dL uL uU kLog ξlog center pay
  let y : ℕ := 2^e
  let sideWidth := f*T
  let o : Mode 0 e 1 zero_lt_one := .ordinary
  let ξ := (k:ℝ)/τ
  let G := 16*R^11*(y:ℝ)*ξ
  let len := length (R*sideWidth)
  obtain ⟨K,z,split,cop,supported⟩ := PhysicalPhases.split h k kp
  have Kp : 0<K := Nat.pos_of_ne_zero (fun h => kp.ne' (by simpa [h] using split))
  have Kk : K≤k := Nat.le_of_dvd kp ⟨z,split⟩
  have hm := Nat.mul_pos hp kp
  have hmK : K≤h*k := Kk.trans (Nat.le_mul_of_pos_left k hp)
  have fp := τp.trans_le τf
  have ξp : 0<ξ := div_pos (Nat.cast_pos.mpr kp) τp
  have Sp : 0<sideWidth := mul_pos fp Tp
  have R2 : 2≤R := Nat.cast_le.mpr big
  have Rp := (by norm_num : (0:ℝ)<2).trans_le R2
  have Xp : 0<X := mul_pos (mul_pos (by norm_num) (pow_pos Rp 11)) Tp
  have ST : sideWidth≤T := mul_le_of_le_one_left Tp.le f1
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have Y0 : 0≤Y := (mul_nonneg (by norm_num : (0:ℝ)≤1/2) H0).trans Ylo
  have pay' : (workScale N+rootScale N*Y)/10≤15*log X-33*log (((h*k:ℕ):ℝ)/τ)-15*log ((1:ℕ):ℝ) := by
    simpa only [Nat.cast_one,log_one,mul_zero,sub_zero] using pay
  obtain ⟨one,wide,_,long,discrepancy⟩ := width (h*k) 1 K T τ f Y o.ask hm hmK Tp τp τf f1 Y0 rfl pay'
  have Gp : 0<G := mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos Rp 11)) (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))) ξp
  have Glog : log G≤2048*Y := by
    have yP : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have Rlog := (log_le_log Rp bsize).trans_eq (log_exp _)
    have L16 := sched.2.1
    have Hbig := sched.2.2.2.2.2.2.1
    have L1 : 1≤L N := (by norm_num : (1:ℝ)≤16).trans L16
    have L3 := pow_le_pow_right₀ L1 (show 3≤16 by decide)
    have paid : 15+33*L N≤H N := by
      nlinarith only [L16,Hbig,L3,mul_nonneg (sub_nonneg.mpr L16) (sq_nonneg (L N)),
        mul_nonneg (sub_nonneg.mpr L16) (zero_le_one.trans L1)]
    change log (16*R^11*(y:ℝ)*ξ)≤_
    rw [log_mul (by positivity) ξp.ne',log_mul (by positivity) yP.ne',
      log_mul (by norm_num) (pow_pos Rp _).ne',log_pow]
    change log 16+(11:ℝ)*log R+Y+log ξ≤_
    linarith only [Rlog,paid,Ylo,Y0,ξlog,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have Klog : log (K:ℝ)≤10*Y := (log_le_log (Nat.cast_pos.mpr Kp) (Nat.cast_le.mpr Kk)).trans kLog
  have plog (p : ℕ) (pp : 0<p) (ph : p≤2^0) : log (p:ℝ)≤7*Y := by
    have eq : p=1 := le_antisymm (by simpa using ph) pp
    rw [eq,Nat.cast_one,log_one]
    positivity
  obtain ⟨bits,ready,ceiling⟩ := cap 0 e h K ⌊X⌋₊ len G o hp hN Kp (Kk.trans kN) X13 Gp
    Ylo Yhi uL uU plog dL Glog Klog long
  have X0 : 0<⌊X⌋₊ := (by decide : 0<(13:ℕ)).trans_le X13
  have Slen : sideWidth≤(len:ℝ) := by
    have a := Nat.le_ceil (2*(R*sideWidth))
    have b := mul_le_mul_of_nonneg_right ((by norm_num : (1:ℝ)≤2).trans R2) Sp.le
    change sideWidth≤((⌈2*(R*sideWidth)⌉₊+2:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_ofNat]
    linarith only [a,b,Sp.le]
  have budget : 2*(⌊X⌋₊:ℝ)*(y:ℝ)*(K:ℝ)/len≤G := by
    have kK : (K:ℝ)/f≤ξ := by
      calc
        _≤(k:ℝ)/f := div_le_div_of_nonneg_right (Nat.cast_le.mpr Kk) fp.le
        _≤_ := div_le_div_of_nonneg_left (Nat.cast_nonneg k) τp τf
    have both := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.floor_le Xp.le) (by norm_num : (0:ℝ)≤2))
      (Nat.cast_nonneg y)) (Nat.cast_nonneg K)
    apply (div_le_div_of_nonneg_right both (Nat.cast_nonneg len)).trans
    apply (div_le_div_of_nonneg_left (by positivity) Sp Slen).trans
    have eq : 2*X*(y:ℝ)*(K:ℝ)/sideWidth=16*R^11*(y:ℝ)*((K:ℝ)/f) := by
      dsimp only [sideWidth,X]
      field_simp [Tp.ne',fp.ne']
      ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left kK (by positivity)
  have radius : X≤(⌊X⌋₊:ℝ)+1 := (Nat.lt_floor_add_one X).le
  obtain ⟨fit,lo,hi⟩ := FifthSourcePositiveRows.centralFit R2 Sp ST X13 radius
    (center.trans (add_le_add_left (div_le_div_of_nonneg_right radius (by norm_num)) (R*T)))
  have pay₁ := discrepancy (start c (R*sideWidth)) ((Nat.cast_le.mpr lo).trans (Nat.floor_le Xp.le))
  have pay₂ := discrepancy (start (-c) (R*sideWidth)) ((Nat.cast_le.mpr hi).trans (Nat.floor_le Xp.le))
  have d0 := (exp_pos _).le.trans dL
  have b := mul_le_mul_of_nonneg_left dL (div_nonneg (Nat.cast_nonneg len) (Nat.cast_nonneg (h*k)))
  have a₁ := pay₁.trans (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ)≤2))
  have a₂ := pay₂.trans (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ)≤2))
  have price := centralPrice o.ask C R sideWidth c G _ d ((D N)^(300000:ℝ)) Rp.le one d0
    (rpow_nonneg (zero_le_one.trans geo.1) _) hp kp ceiling wide a₁ a₂
  have arithmetic : AllAngleGaussianField.Setup o.ask T₀ C P₀ h k v Z c R
      (FifthSourcePositiveRows.allowance R ((D N)^(300000:ℝ)) d) := by
    refine ⟨K,z,⌊X⌋₊,G,tilt e u,hp,Kp,hm,split,cop,supported,?_,X0,?_,?_,?_,?_,?_⟩
    · rwa [ZW]
    · rwa [ZW]
    · rwa [ZW]
    · rwa [ZW]
    · have hu := FifthSourcePositiveRows.residueUnit hp kp (x:=v) (step:=(h:ℤ)) (t:=0) unit
        (Int.natAbs_natCast h)
      simpa only [mul_zero,sub_zero] using hu
    · rwa [GaussianPair.Mesh.scale,ZW,Zstep]
  exact central e h k o.ask v Z c R _ bits arithmetic (fun i => by
    simp only [GaussianSlice.pos,Zo,Zstep,physical,Int.cast_add,Int.cast_mul,Int.cast_natCast])

end Wave3GProjectedNearRows

#print axioms Wave3GProjectedNearRows.row
