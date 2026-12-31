/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GAncestorWindows
public import Wave3GSignedParameters
public import Wave3GConditionedPrice

@[expose] public section

noncomputable section
namespace Wave3GPreparedBulkAxis

open Real Filter Finset IntegerInputScales OriginalUniformSignedScales
open PhysicalSignedPartition OriginalUniformCellGeometry SignedCellTransport
open FifthOwnRationalPopulation (rootScale workScale)
open Wave3GAncestorWindows
open scoped Topology Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000

/-- A projected, divided and content-stripped bulk axis. The caller
supplies the spectral margin and endpoint estimates at its actual
Gaussian radius. This constructs every signed reflected window and
its RH/GRH arithmetic certificate. -/
theorem prepared (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃J : ℝ, 0≤J ∧ ∀(v T vr u₀ : ℝ) (P₀ : ℕ), ∀ᶠ N : ℕ in atTop,
    ∀(e k h degree : ℕ) (kp : 0<k) (hp : 0<h)
      (stride intercept slope : ℤ) (_ : h=Int.natAbs stride)
      (width center : ℝ) (wp : 0<width),
      let X := 8*(N.size:ℝ)^11*width
      let Y := levelY e
      let r := exp (-(printedMeshCost N 100 (degree:ℝ)))
      let b := X/(((2^e:ℕ):ℝ)^(256:ℝ))
      |center|≤X → 2≤X → (1/2:ℝ)*H N≤Y → Y≤workScale N →
      (1:ℝ)≤degree → (degree:ℝ)≤2048*rootScale N →
      h≤N → k≤N → log (k:ℝ)≤10*Y → intercept.natAbs.Coprime h →
      (workScale N+rootScale N*Y)/10≤15*log X-33*log ((h*k:ℕ):ℝ) →
      (∀x : ℕ,b/2≤x → (x:ℝ)≤X →
        let u := FixedContentBand.index e x 1
        0<x ∧ rootScale N≤10*u ∧ u≤3*rootScale N ∧
          exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e x 1) →
      ∃K : ℕ, 0<K ∧ K∣k ∧ h.Coprime K ∧
      ∃G : Mesh (h*k) X r b,
        ∀i : Slot G.grid,
          let w := window kp hp stride intercept slope G.grid i width center wp
          ∃p : SignedPhysicalPlane.Prepared (h:=h) (K:=K) w kp (.ordinary (e:=e))
            N Y (maxTilt 2048) J (power 2048) 2 v T vr u₀
            (32*(N.size:ℝ)^11) (16*(N.size:ℝ)^11*r) (32*257*L N) P₀ ⌊X⌋₊, 8≤p.u ∧ rootScale N≤10*p.u := by
  obtain ⟨J,J0,par⟩ := Wave3GSignedParameters.retainedParameters rh grh 100 1
    (by norm_num) zero_lt_one
  refine ⟨J,J0,?_⟩
  intro v T vr u₀ P₀
  filter_upwards [par v T u₀ P₀,
    Wave3GSignedParameters.radialFromIndices 256 vr (by norm_num),
    spectralGrid 2048 100 256 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    geometry]
    with N params radial mesh geo
  intro e k h degree kp hp stride intercept slope hEq width center wp X Y r b centerCap Xbig Ylo Yhi
    degLo degHi hn kn logK unit spectral endpoints
  have Xp : 0<X := (by norm_num : (0:ℝ)<2).trans_le Xbig
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have root0 : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have work0 : 0≤workScale N := mul_nonneg root0 H0
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) H0).trans Ylo
  have mPos := Nat.mul_pos hp kp
  have raw := mesh e (h*k) 1 degree X degLo degHi mPos (by decide) Xp
    (by change H N≤2048*Y; linarith only [Ylo,Y0])
    (by
      simp only [Nat.cast_one,log_one,mul_zero,sub_zero]
      change (1/10:ℝ)*(workScale N+rootScale N*Y)≤_
      linarith only [spectral])
  obtain ⟨rp,rHalf,⟨G⟩,debt⟩ := raw
  have bp : 0<b := div_pos Xp (rpow_pos_of_pos (by positivity) _)
  obtain ⟨K,z,split,cop,supported⟩ := PhysicalPhases.split h k kp
  have kd : K∣k := ⟨z,split⟩
  have Kp : 0<K := Nat.pos_of_ne_zero (fun zero => kp.ne' (by simpa [zero] using split))
  have Kk : K≤k := Nat.le_of_dvd kp kd
  have Klog : log (K:ℝ)≤10*Y :=
    (log_le_log (Nat.cast_pos.mpr Kp) (Nat.cast_le.mpr Kk)).trans logK
  refine ⟨K,Kp,kd,cop,G,?_⟩
  intro i w
  have period : w.period=h*k := rfl
  have lenEq : w.len=(chart G.grid i).len := rfl
  let cDebt := (workScale N+rootScale N*Y)/640
  have cDebtEq : cDebt=(1/10:ℝ)/64*(ShortDescent.work N+(D N)^(1/3:ℝ)*levelY e) := by
    change _ = (1/10:ℝ)/64*(workScale N+rootScale N*Y)
    dsimp only [cDebt]
    ring
  have pay : 32*cDebt+32*(log X-(log (r*b)-log 4))≤
      15*log X-33*log ((h*k:ℕ):ℝ)-
        15*log (PhysicalProgressionMargin.parent (PhysicalPointTest.test (.ordinary (e:=e))):ℝ) := by
    rw [cDebtEq]
    simpa only [PhysicalPointTest.test,PhysicalProgressionMargin.parent] using debt
  obtain ⟨c,ordinary,cPrice,cNode⟩ := phaseCell (w:=w) G i bp rp rfl lenEq period rfl z split cop supported
    (unitResidues kp hp hEq _ _ G.grid i _ _ wp unit) (.ordinary (e:=e)) cDebt pay
  have phaseOrd : c.ask=(OriginalMainCalibration.Mode.ordinary (e:=0) (e':=e) (ω0:=zero_lt_one)).ask :=
    ordinary
  obtain ⟨xLow,lenp,lLo,lHi,start,len⟩ := G.cell i
  have xLower : b/2≤c.x := cNode ▸ xLow
  have xUpper : (c.x:ℝ)≤X := by
    rw [cNode]
    exact ((Nat.cast_le.mpr (Nat.le_succ _)).trans start)
  have xRef := endpoints c.x xLower xUpper
  have yBound : ∀p : ℕ,0<p → p≤(2:ℕ)^0 → log (p:ℝ)≤7*Y := by
    intro p pp h
    have eq : p=1 := by simpa using le_antisymm h pp
    rw [eq,Nat.cast_one,log_one]
    exact mul_nonneg (by norm_num) Y0
  have all : ∀p : ℕ,0<p → p≤(2:ℕ)^0 →
      0<c.x ∧ rootScale N≤10*FixedContentBand.index e c.x p ∧
      FixedContentBand.index e c.x p≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e c.x p := by
    intro p pp pu
    have eq : p=1 := by simpa using le_antisymm pu pp
    rwa [eq]
  have long := scalarWidth G bp rp mPos work0 (mul_nonneg root0 Y0)
    (P:=1) (by simpa only [Nat.cast_one,log_one,mul_zero,sub_zero] using spectral)
    (by simpa only [cDebt,cDebtEq] using debt) i
  have debtLower : workScale N/2048≤c.debt := by
    rw [cPrice]
    dsimp only [cDebt]
    linarith only [work0,mul_nonneg root0 Y0]
  have lowerRatio : r/4≤(w.len:ℝ)/c.x := by
    rw [lenEq,cNode]
    linarith only [rp,lLo]
  have upperRatio : (w.len:ℝ)/c.x≤2*r := by rwa [lenEq,cNode]
  obtain ⟨idx,index8,parameter⟩ := params 0 e degree h k K w .ordinary c hp Kp hn (Kk.trans kn)
    phaseOrd Ylo Yhi degLo degHi yBound all lowerRatio upperRatio Klog long debtLower
  obtain ⟨pp,lo,hi,_⟩ := endpoints ⌊X⌋₊
    (by
      have half : X/2≤(⌊X⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one X,Xbig]
      have y1 : (1:ℝ)≤((2^e:ℕ):ℝ) := Nat.one_le_cast.mpr (Nat.pow_pos (by decide))
      have small : b≤X := div_le_self Xp.le (one_le_rpow y1 (by norm_num))
      linarith only [half,small])
    (Nat.floor_le Xp.le)
  have halfBound : X/(2*(((2^e:ℕ):ℝ)^(256:ℝ)))≤c.x := by
    have eq : X/(2*(((2^e:ℕ):ℝ)^(256:ℝ)))=b/2 := by
      dsimp only [b]
      rw [div_div,mul_comm]
    rwa [eq]
  have xrad := radial e c.x 1 X Xp xRef.1 (by decide) xRef.1 Ylo Yhi lo hi halfBound xUpper
  have radial' : RadialReferenceCharge.admitted (.ordinary (e:=e)) vr
      (log (((⌊X⌋₊:ℕ):ℝ)/c.x)) (32*257*L N) ⌊X⌋₊ c.x h := by
    change RadialReferenceCharge.RangeAt vr _ (32*257*L N) e ⌊X⌋₊ c.x 1
    simpa only [show (256:ℝ)+1=257 by norm_num] using xrad
  obtain ⟨sread,scoord⟩ := windowOscillation w kp N X r (rHalf.trans (by norm_num)) rfl centerCap start len
  exact ⟨⟨_,c,ordinary,idx,parameter.some,radial',sread,scoord⟩,index8,xRef.2.1⟩

end Wave3GPreparedBulkAxis

#print axioms Wave3GPreparedBulkAxis.prepared
