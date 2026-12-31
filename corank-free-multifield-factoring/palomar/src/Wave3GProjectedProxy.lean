/- SPDX-License-Identifier: MIT -/
/-
Portions adapted from Adam Brown's OriginalMainScalarTypical.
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

public import Wave3GAncestorCertificate
public import OriginalMainScalarTypical
import all OriginalMainScalarTypical

@[expose] public section

noncomputable section
namespace Wave3GProjectedProxy

open Finset Filter Real IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open Wave3GProjectedGridIntegral Wave3GProjectedSignedScore
open PhysicalSignedPartition PhysicalGeometricCells OriginalUniformCellGeometry
open SignedPhysicalScore SignedCellTransport PhysicalPointTest OriginalScalarScoreTypical
open scoped Classical Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000

/-- The proxy subtracted in the signed rectangle residual, using the
fixed single-site radial grid. -/
def proxy {k h e N X P₀ : ℕ} {kp : 0<k} {o : Request e}
    {Y A J V rate v T vr u₀ Rosc δ S : ℝ}
    (p : GridCertificate (h:=h) kp o N X Y A J V rate v T vr u₀ Rosc δ S P₀) (m : ℕ) : ℝ :=
  (test o).read m-p.residual m

theorem onCell {k h e N X P₀ : ℕ} {kp : 0<k} {o : Request e}
    {Y A J V v T vr u₀ Rosc δ S : ℝ}
    (p : GridCertificate (h:=h) kp o N X Y A J V 2 v T vr u₀ Rosc δ S P₀)
    (i : Slot p.grid) (m : ℕ) (hm : m∈block p.grid.X p.grid.r i.1.val) :
    proxy p m=PhysicalSignedPhase.proxy (test o) (p.windows i).c.x
      (p.axis.window p.grid i).len h (IntegerPhaseDenominator.z N) (IntegerPhaseDenominator.U N 2)
      (correctedRef o h (p.windows i).c.x)
      (m.gcd (DeterminantExceptions.modulus (IntegerPhaseDenominator.z N) h)) := by
  have inside : m∈PhysicalPairResidual.interval (p.axis.window p.grid i) := by
    apply mem_Ico.mpr
    have top := Nat.floor_mono (down p.grid.xp p.grid.rp (Nat.le_succ i.1.val))
    have z := mem_Ioc.mp hm
    change node p.grid.X p.grid.r (i.1.val+1)≤node p.grid.X p.grid.r i.1.val at top
    change node p.grid.X p.grid.r (i.1.val+1)<m ∧ m≤node p.grid.X p.grid.r i.1.val at z
    change node p.grid.X p.grid.r (i.1.val+1)+1≤m ∧
      m<node p.grid.X p.grid.r (i.1.val+1)+1+length p.grid.X p.grid.r i.1.val
    dsimp only [length]
    omega
  have value := SinglePointResidual.range (p.windows i).c o N 2 p.grid i
    (p.windows i).same rfl rfl m inside
  unfold proxy GridCertificate.residual
  rw [value]
  dsimp only [ScheduledSignedWindow.actualResidual,PhysicalPhaseBudget.residual]
  rw [(p.windows i).same,sub_sub_cancel]

theorem cellNode {k h e N X P₀ : ℕ} {kp : 0<k} {o : Request e}
    {Y A J V rate v T vr u₀ Rosc δ S : ℝ}
    (p : GridCertificate (h:=h) kp o N X Y A J V rate v T vr u₀ Rosc δ S P₀) (i : Slot p.grid) :
    (p.windows i).c.x=node p.grid.X p.grid.r (i.1.val+1) := by
  have t := (p.windows i).c.start
  change node p.grid.X p.grid.r (i.1.val+1)+1=(p.windows i).c.x+1 at t
  omega

theorem residual_unit {k h e N X P₀ : ℕ} {kp : 0<k} {o : Request e}
    {Y A J V rate v T vr u₀ Rosc δ S : ℝ}
    (p : GridCertificate (h:=h) kp o N X Y A J V rate v T vr u₀ Rosc δ S P₀) :
    ∀m,|p.residual m|≤1 := by
  apply SinglePointResidual.unit
  intro i
  let t : Slot p.grid := (i,true)
  let w := p.windows t
  have beta (n : ℕ) (hn : n∈parents w.c.ask h) : 0<FixedContentBand.beta e w.c.x n :=
    (by norm_num : (0:ℝ)<1/2).trans_le (w.sizes.parents n hn).2.2.2.1
  have pos := (UnitReferenceCeiling.reference w.c.ask h w.c.x p.hpos beta).1
  rw [w.same] at pos
  exact cellNode p t ▸ pos

/-- The whole-grid proxy is bounded by its ordinary outer reference.
This holds at bad scalar values as well. -/
theorem cap (rh : RiemannHypothesis) :
    ∃vr : ℝ,∀ᶠ N : ℕ in atTop,∀ {k h e X P₀ : ℕ} {kp : 0<k} {o : Request e}
      {Y A J V v T u₀ Rosc δ : ℝ},
    ∀ (p : GridCertificate (h:=h) kp o N X Y A J V 2 v T vr u₀ Rosc δ (32*257*L N) P₀),
    0<X → h≤N → ∀m,0≤proxy p m ∧ proxy p m≤exp (9000*L N)*ref o X h := by
  obtain ⟨vr,compare⟩ := RadialReferenceCharge.actual rh
  refine ⟨vr,?_⟩
  filter_upwards [OriginalMainProxyRadial.sizePrice,Ltop.eventually_ge_atTop 1] with N hsize L1
  intro k h e X P₀ kp o Y A J V v T u₀ Rosc δ p Xp hn m
  by_cases inside : ∃i : Fin p.grid.J,m∈block p.grid.X p.grid.r i.val
  · obtain ⟨i,hi⟩ := inside
    let j : Slot p.grid := (i,true)
    let w := p.windows j
    rw [onCell p j m hi]
    have beta (n : ℕ) (hn : n∈parents w.c.ask h) : 0<FixedContentBand.beta e w.c.x n :=
      (by norm_num : (0:ℝ)<1/2).trans_le (w.sizes.parents n hn).2.2.2.1
    obtain ⟨nonneg,ceil⟩ := UnitReferenceCeiling.reference w.c.ask h w.c.x p.hpos beta
    rw [w.same] at nonneg ceil
    have upper := compare e X w.c.x h o (32*257*L N) w.sizes.size Xp w.c.positive w.reference
    refine ⟨PhysicalSignedPhase.proxyNonneg _ _ _ _ _ _ nonneg _,?_⟩
    apply (min_le_right _ _).trans
    have step : (h.size:ℝ)≤exp (3*L N) :=
      (Nat.cast_le.mpr (Nat.size_le_size hn)).trans hsize
    have price : 2*((h.size:ℝ)*exp (4+32*257*L N))≤exp (9000*L N) := by
      calc
        _ ≤ 2*(exp (3*L N)*exp (4+32*257*L N)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right step (exp_pos _).le) (by norm_num)
        _ = exp (log 2+3*L N+(4+32*257*L N)) := by simp only [exp_add,exp_log (by norm_num : (0:ℝ)<2)]; ring
        _ ≤ _ := exp_le_exp.mpr (by
          linarith only [L1,Real.log_two_lt_d9])
    calc
      _ ≤ 2*((h.size:ℝ)*ref o w.c.x h) := mul_le_mul_of_nonneg_left ceil (by norm_num)
      _ ≤ 2*((h.size:ℝ)*(exp (4+32*257*L N)*ref o X h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg _)) (by norm_num)
      _ = (2*((h.size:ℝ)*exp (4+32*257*L N)))*ref o X h := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right price (refNonneg _ _ _)
  · have value : p.residual m=(test o).read m := by
      unfold GridCertificate.residual SinglePointResidual.read
      exact dite_eq_right inside
    unfold proxy
    rw [value,sub_self]
    exact ⟨le_rfl,mul_nonneg (exp_pos _).le (refNonneg _ _ _)⟩

/-- Every partner's determinant yields the same single-site score
on the fixed radial mesh of the projected axis. -/
theorem residual_at_radius {k h e N X P₀ : ℕ} {kp : 0<k} {o : Request e}
    {Y A J V rate v T vr u₀ Rosc δ S Xr r b : ℝ}
    (p : GridCertificate (h:=h) kp o N X Y A J V rate v T vr u₀ Rosc δ S P₀)
    (G : Mesh (h*k) Xr r b) (same : p.grid=G.grid) :
    p.residual=SinglePointResidual.read o h N (radialCount Xr r b) rate Xr r := by
  unfold GridCertificate.residual
  rw [same,G.outer,G.step,G.count]

/-- The proxy is identified by the fixed site's ordinary radial profile
before choosing any partner or Gaussian tag. -/
theorem proxy_at_radius {k h e N X P₀ : ℕ} {kp : 0<k} {o : Request e}
    {Y A J V rate v T vr u₀ Rosc δ S Xr r b : ℝ}
    (p : GridCertificate (h:=h) kp o N X Y A J V rate v T vr u₀ Rosc δ S P₀)
    (G : Mesh (h*k) Xr r b) (same : p.grid=G.grid) :
    proxy p=fun m => (test o).read m-
      SinglePointResidual.read o h N (radialCount Xr r b) rate Xr r m := by
  funext m
  unfold proxy
  rw [residual_at_radius p G same]

/-- Center the actual proxy at the positive ordinary reference on
all typical scalar values of a prepared projected grid. -/
theorem typical (rh : RiemannHypothesis) (J : ℝ) :
    ∃T : ℝ,0<T ∧ ∀ᶠ N : ℕ in atTop,∀ {k h e P₀ : ℕ} {kp : 0<k}
      {V vr u₀ Rosc δ S X r b : ℝ},
    ∀ (G : Mesh (h*k) X r b)
      (p : GridCertificate (h:=h) kp (.ordinary (e:=e)) N ⌊X⌋₊
        (levelY e) (maxTilt 2048) J V 2 1 T vr u₀ Rosc δ S P₀),
    p.grid=G.grid →
    (∀i,8≤(p.windows i).u ∧ rootScale N≤10*(p.windows i).u) →
    (1/2:ℝ)*H N≤levelY e → levelY e≤workScale N →
    b=X/(((2^e:ℕ):ℝ)^(256:ℝ)) → r≤1 → 2≤X → exp ((L N)^16)≤X →
    (∀x : ℕ,b/2≤x → (x:ℝ)≤X →
      let u := FixedContentBand.index e x 1
      0<x ∧ rootScale N≤10*u ∧ u≤3*rootScale N ∧
        exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e x 1) →
    ∀m,¬OriginalMainScalarTypical.bad N h X m →
    |proxy p m-ref (.ordinary (e:=e)) ⌊X⌋₊ h|≤
      ((D N)^(-(1/4:ℝ))/4)*ref (.ordinary (e:=e)) ⌊X⌋₊ h := by
  obtain ⟨T,Tp,scalar⟩ := OriginalScalarScoreTypical.cell rh (maxTilt 2048) J
    (by norm_num [maxTilt])
  refine ⟨T,Tp,?_⟩
  filter_upwards [scalar,OriginalScalarShiftTypical.shifted rh,geometry,IntegerInputScales.schedule 2]
    with N cell shifted geo sched
  intro k h e P₀ kp V vr u₀ Rosc δ S X r b G p eq index Ylo Yhi bEq r1 Xbig Xexp
    endpoints m good
  have Xp : 0<X := (by norm_num : (0:ℝ)<2).trans_le Xbig
  have H0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have Y0 : 0≤levelY e := (mul_nonneg (by norm_num) H0).trans Ylo
  have D0 := zero_le_one.trans geo.1
  let Λ := (L N)^16
  let cutoff := X*exp (-Λ)
  have cutoff1 : 1≤cutoff := by
    have one := mul_le_mul_of_nonneg_right Xexp (exp_pos (-Λ)).le
    rwa [←exp_add,add_neg_cancel,exp_zero] at one
  have bSmall : b≤cutoff := by
    have y : (0:ℝ)<((2^e:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
    have Hbig := sched.2.2.2.2.2.2.1
    have le : Λ≤256*levelY e := by linarith only [Hbig,Ylo,H0]
    rw [bEq,show cutoff=X/exp Λ by simp [cutoff,exp_neg,div_eq_mul_inv]]
    apply div_le_div_of_nonneg_left Xp.le (exp_pos _)
    rw [rpow_def_of_pos y]
    exact exp_le_exp.mpr (le.trans_eq (mul_comm _ _))
  have inLow : (node p.grid.X p.grid.r p.grid.J:ℝ)≤2*cutoff := by
    rw [eq]
    exact G.inner.trans (mul_le_mul_of_nonneg_left bSmall (by norm_num))
  have inHigh : (m:ℝ)≤X := le_of_not_gt fun u => good (Or.inr (Or.inr u))
  have high : m≤node p.grid.X p.grid.r 0 := by
    rw [eq,G.outer,node,level,pow_zero,div_one]
    exact Nat.le_floor inHigh
  have low' : OriginalMainProxyRadial.threshold N X<(m:ℝ) :=
    lt_of_not_ge fun u => good (Or.inr (Or.inl u))
  have low : 4*cutoff<(m:ℝ) := by simpa only [cutoff,Λ,OriginalMainProxyRadial.threshold,mul_assoc] using low'
  have loNode : node p.grid.X p.grid.r p.grid.J<m :=
    Nat.cast_lt.mp (lt_of_le_of_lt (by linarith only [inLow,cutoff1]) low)
  obtain ⟨i,hi,hm⟩ := (covers p.grid.xp p.grid.rp p.grid.J m).mpr ⟨loNode,high⟩
  let j : Slot p.grid := (⟨i,hi⟩,true)
  let x := (p.windows j).c.x
  let Z := ⌊X⌋₊
  let o : Request e := .ordinary
  let Δ := delta N
  have xnode : x=node p.grid.X p.grid.r (i+1) := cellNode p j
  let ii : Slot G.grid := (⟨i,by rw [←eq];exact hi⟩,true)
  have xLo : b/2≤(x:ℝ) := by
    rw [xnode,eq]
    exact (G.cell ii).1
  have xHi : (x:ℝ)≤X := by
    rw [xnode,eq]
    exact (Nat.cast_le.mpr (Nat.le_succ _)).trans (G.cell ii).2.2.2.2.1
  have xClose : cutoff≤(x:ℝ) := by
    by_contra! below
    have nn := down p.grid.xp p.grid.rp (Nat.le_succ i)
    have nz : 0≤level p.grid.X p.grid.r (i+1) :=
      div_nonneg p.grid.xp (pow_nonneg (add_nonneg (by norm_num) p.grid.rp.le) _)
    have mU : (m:ℝ)≤level p.grid.X p.grid.r i :=
      (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (nz.trans nn))
    rw [PhysicalGeometricCells.edge p.grid.rp i] at mU
    have dust := Nat.lt_floor_add_one (level p.grid.X p.grid.r (i+1))
    change level p.grid.X p.grid.r (i+1)<(node p.grid.X p.grid.r (i+1):ℝ)+1 at dust
    rw [←xnode] at dust
    have a := mul_le_mul_of_nonneg_left dust.le (by linarith only [p.grid.rp] : 0≤1+p.grid.r)
    have rHalf : p.grid.r≤1 := by simpa only [eq,G.step] using r1
    have l := mul_le_mul_of_nonneg_right (show 1+p.grid.r≤2 by linarith only [rHalf])
      (show 0≤(x:ℝ)+1 by positivity)
    linarith only [low,mU.trans (a.trans l),cutoff1,below]
  have xP : 0<x := (endpoints x xLo xHi).1
  have zx : x≤Z := Nat.le_floor xHi
  have ZP := xP.trans_le zx
  have zHi : (Z:ℝ)≤X := Nat.floor_le Xp.le
  have zLo : b/2≤(Z:ℝ) := xLo.trans (Nat.cast_le.mpr zx)
  have logCap : log ((Z:ℝ)/x)≤Λ := by
    apply (log_le_iff_le_exp (div_pos (Nat.cast_pos.mpr ZP) (Nat.cast_pos.mpr xP))).mpr
    apply (div_le_iff₀ (Nat.cast_pos.mpr xP)).mpr
    apply zHi.trans
    rw [mul_comm,←div_le_iff₀ (exp_pos Λ),div_eq_mul_inv,←exp_neg]
    exact xClose
  have zEnd := endpoints Z zLo zHi
  have xEnd := endpoints x xLo xHi
  have a0 : 0≤rootScale N := rpow_nonneg D0 _
  have dpos := (exp_pos _).trans_le zEnd.2.2.2
  have localNear := shifted e Z x 1 xP zx (by decide)
    (by linarith only [zEnd.2.1,a0]) (by linarith only [zEnd.2.2.1,a0])
    (by linarith only [Ylo,H0]) (by linarith only [Yhi,Y0]) logCap
    ((exp_pos _).trans_le xEnd.2.2.2) dpos
  let s := m.gcd (DeterminantExceptions.modulus (IntegerPhaseDenominator.z N) h)
  have sg : s≤smallScore N := le_of_not_gt fun v => good (Or.inl v)
  have sd : s∣DeterminantExceptions.modulus (IntegerPhaseDenominator.z N) h := Nat.gcd_dvd_right _ _
  obtain ⟨eight,fit⟩ := index j
  have close := cell (p.windows j).u (levelY e) V P₀ k h p.K e (p.axis.window p.grid j)
    (p.windows j).c kp p.hpos eight fit (p.windows j).sizes s sd sg
  dsimp only at close
  rw [(p.windows j).same,←onCell p j m hm] at close
  change |proxy p m-ref o x h|≤Δ*ref o x h at close
  change |ref o x h-ref o Z h|≤Δ*ref o Z h at localNear
  have Δ0 : 0≤Δ := by dsimp [Δ,delta];positivity
  have Δ1 : Δ≤1 := by
    have bound := rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)
    dsimp only [Δ,delta]
    linarith only [bound]
  have d0 := refNonneg o Z h
  have n : ref o x h≤2*ref o Z h := by
    have b := (abs_le.mp localNear).2
    have z := mul_le_mul_of_nonneg_right Δ1 d0
    linarith only [b,z]
  apply (abs_sub_le _ _ _).trans ((add_le_add close localNear).trans ?_)
  have q := mul_le_mul_of_nonneg_left n Δ0
  have e3 : 3*Δ≤(D N)^(-(1/4:ℝ))/4 := by
    dsimp only [Δ,delta]
    linarith only [rpow_nonneg D0 (-(1/4:ℝ))]
  have z := mul_le_mul_of_nonneg_right e3 d0
  linarith only [q,z]

end Wave3GProjectedProxy

#print axioms Wave3GProjectedProxy.cap
#print axioms Wave3GProjectedProxy.typical
