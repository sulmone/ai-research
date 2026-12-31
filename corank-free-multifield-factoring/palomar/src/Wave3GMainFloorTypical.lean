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

public import Wave3GMainFloorProxy
public import OriginalMainScalarTypical
import all OriginalMainScalarTypical

@[expose] public section

noncomputable section
namespace Wave3GMainFloorTypical

open Filter Real Finset IntegerInputScales OriginalMainCalibration OriginalUniformSignedScales
open OriginalUniformCellGeometry OriginalScalarScoreTypical PhysicalGeometricCells PhysicalSignedPartition
open PhysicalPointTest SignedPhysicalScore FixedContentBand SignedCellTransport
open FifthOwnRationalPopulation (rootScale scaleTop timeTop workScale)
open Wave3GMainRetimedIdealPair (AxisBounds)
open Wave3GMainRetimedFarPair (score)
open scoped Classical BigOperators Topology

set_option maxRecDepth 16500
set_option maxHeartbeats 7800000

/-- The canonical retimed proxy is close to the actual smooth
reference outside Brown's original scalar bad event. The inputs are
the retimed point's deterministic width and smooth certificates. -/
theorem typical (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ (n e e' h : ℕ) (X : ℝ) (o : Mode e e' ω ω0),
    0<h → h≤N → 0<X → (n:ℝ)+2≤2048*rootScale N →
    (47/50:ℝ)*H N≤levelY e' → levelY e'≤workScale N →
    (L N)^16≤log X →
    (∀ p : ℕ,0<p → p≤2^e → log (p:ℝ)≤7*levelY e') →
    (workScale N+rootScale N*levelY e')/10≤15*log X-33*log (h:ℝ)-
      15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) →
    AxisBounds N e e' X →
    ∀m : ℕ,¬OriginalMainScalarTypical.bad N h X m →
    let d := ref o.ask ⌊X⌋₊ h
    |((test o.ask).read m-score N n e' h X o.ask m)-d|≤(D N)^(-(1/4:ℝ))*d := by
  let cg := Link1AcceptedClosure.production_character_grh grh
  obtain ⟨J,_J0,price⟩ := Wave3GMainFloorCalibration.retainedParameters rh cg 100 ω (by norm_num) ω0
  obtain ⟨T,_,scalar⟩ := OriginalScalarScoreTypical.cell rh (maxTilt 2048) J (by norm_num [maxTilt])
  filter_upwards [price 1 T 8 1,scalar,OriginalScalarShiftTypical.shifted rh,
    spectralGrid 2048 100 256 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    geometry,IntegerInputScales.schedule 2,scaleTop.eventually_ge_atTop 2048,
    timeTop.eventually_ge_atTop 100] with N parameters scalar shifted grid geo sched ax Hbig
  intro n e e' h X o hp hN Xp dU Yl Yu logWidth pLog direct axis m good d
  let Y := levelY e'
  let W := workScale N
  let a := rootScale N
  let y : ℕ := 2^e'
  let r := exp (-(printedMeshCost N 100 ((n:ℝ)+2)))
  let B' := X/(y:ℝ)^(256:ℝ)
  let s := m.gcd (DeterminantExceptions.modulus (IntegerPhaseDenominator.z N) h)
  let δ := delta N
  let P := PhysicalProgressionMargin.parent (test o.ask)
  let debt := (W+a*Y)/640
  have H0 : 0≤H N := (by norm_num : (0:ℝ)≤100).trans Hbig
  have Y1 : 1≤Y := by change (47/50:ℝ)*H N≤Y at Yl;linarith only [Yl,Hbig]
  have Yp : 0<Y := zero_lt_one.trans_le Y1
  have W0 : 0≤W := Yp.le.trans Yu
  have a0 : 0≤a := by linarith only [ax]
  have aY : 0≤a*Y := mul_nonneg a0 Yp.le
  have yP : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Bp : 0<B' := div_pos Xp (rpow_pos_of_pos yP _)
  have Yprice : H N≤2048*levelY e' := by
    change H N≤2048*Y
    change (47/50:ℝ)*H N≤Y at Yl
    linarith only [Yl,Y1,H0]
  have d1 : (1:ℝ)≤(n:ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨rp,rh,⟨G⟩,trim⟩ := grid e' h P ((n:ℝ)+2) X d1 dU hp o.spectralParent.1 Xp Yprice
    (by change (1/10:ℝ)*(W+a*Y)≤_; linarith only [direct])
  have JG : radialCount X r B'=G.grid.J := G.count
  have HL : (L N)^16≤H N := sched.2.2.2.2.2.2.1
  have cutSmall : (L N)^16≤256*Y := by
    change (47/50:ℝ)*H N≤Y at Yl
    linarith only [HL,Yl,H0]
  have low : B'≤X*exp (-(L N)^16) := by
    have ay : exp ((L N)^16)≤exp (256*log (y:ℝ)) := exp_le_exp.mpr cutSmall
    rw [←log_rpow yP,exp_log (rpow_pos_of_pos yP _)] at ay
    dsimp only [B']
    have e : X*exp (-(L N)^16)=X/exp ((L N)^16) := by rw [exp_neg,div_eq_mul_inv]
    rw [e]
    exact div_le_div_of_nonneg_left Xp.le (exp_pos _) ay
  have mhi : OriginalMainProxyRadial.threshold N X<(m:ℝ) :=
    lt_of_not_ge fun v => good (Or.inr (Or.inl v))
  have mout : (m:ℝ)≤X := le_of_not_gt fun v => good (Or.inr (Or.inr v))
  have mm : m≤node G.grid.X G.grid.r 0 := by
    rw [G.outer,node,level,pow_zero,div_one]
    exact Nat.le_floor mout
  have ml : node G.grid.X G.grid.r G.grid.J < m := by
    have q : (node G.grid.X G.grid.r G.grid.J:ℝ)≤OriginalMainProxyRadial.threshold N X := by
      change _≤4*X*exp (-(L N)^16)
      have u := mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ)≤2)
      have v := (mul_pos Xp (exp_pos (-(L N)^16))).le
      linarith only [G.inner,u,v]
    exact Nat.cast_lt.mp (q.trans_lt mhi)
  obtain ⟨i,ij,mi⟩ := (PhysicalGeometricCells.covers G.grid.xp G.grid.rp G.grid.J m).mpr ⟨ml,mm⟩
  let j : Slot G.grid := (⟨i,ij⟩,true)
  let x := node G.grid.X G.grid.r (i+1)
  let len := (chart G.grid j).len
  obtain ⟨xp,lp,_,_,_,xLen⟩ := chartBounds G j Bp rp
  have xL : B'/2≤(x:ℝ) := (G.cell j).1
  have xU : (x:ℝ)≤X := (Nat.cast_le.mpr (Nat.le_add_right x len)).trans xLen
  have xmin : X/(2*(y:ℝ)^(256:ℝ))≤(x:ℝ) := by
    rw [mul_comm (2:ℝ),←div_div]
    exact xL
  have nearCut : 1≤X*exp (-(L N)^16) := by
    apply (log_le_log_iff zero_lt_one (mul_pos Xp (exp_pos _))).mp
    rw [log_one,log_mul Xp.ne' (exp_pos _).ne',log_exp]
    linarith only [logWidth]
  have near' : X*exp (-(L N)^16)≤(x:ℝ) := by
    by_contra! below
    have nn := down G.grid.xp G.grid.rp (Nat.le_succ i)
    have d0 : 0≤level G.grid.X G.grid.r (i+1) := div_nonneg G.grid.xp
      (pow_nonneg (add_nonneg (by norm_num) G.grid.rp.le) _)
    have mU : (m:ℝ)≤level G.grid.X G.grid.r i :=
      (Nat.cast_le.mpr (mem_Ioc.mp mi).2).trans (Nat.floor_le (d0.trans nn))
    rw [PhysicalGeometricCells.edge G.grid.rp i] at mU
    have dust := Nat.lt_floor_add_one (level G.grid.X G.grid.r (i+1))
    change level G.grid.X G.grid.r (i+1)<(x:ℝ)+1 at dust
    have a := mul_le_mul_of_nonneg_left dust.le (by linarith only [G.grid.rp] : 0≤1+G.grid.r)
    have hh : G.grid.r≤1 := by rw [G.step];exact rh.trans (by norm_num)
    have b := mul_le_mul_of_nonneg_right (show 1+G.grid.r≤2 by linarith only [hh])
      (show 0≤(x:ℝ)+1 by positivity)
    have lim := mU.trans (a.trans b)
    change 4*X*exp (-(L N)^16)<(m:ℝ) at mhi
    linarith only [mhi,lim,nearCut,below]
  let window : Window 1 := ⟨fun _ => 1,h,hp,(chart G.grid j).start,len,G.grid.wide j.1,1,by decide,0,1,by norm_num⟩
  have unit (j : Fin 1) : h.Coprime (window.residue j) := by
    change h.Coprime (((1 * 1 : ℤ) : ZMod h).val)
    rw [one_mul,Int.cast_one,ZMod.val_one_eq_one_mod]
    by_cases ho : h=1
    · subst h;exact Nat.coprime_one_left _
    · rw [Nat.mod_eq_of_lt (show 1<h by omega)]
      exact Nat.coprime_one_right _
  have tr :
      32*debt+32*(log X-(log (r*B')-log 4))≤15*log X-33*log (h:ℝ)-15*log (P:ℝ) := by
    change 32*((1/10:ℝ)/64*(W+a*Y))+32*(log X-(log (r*B')-log 4))≤_ at trim
    have id : (1/10:ℝ)/64*(W+a*Y)=debt := by dsimp only [debt];ring
    simpa only [id] using trim
  obtain ⟨c,co,cd,cx⟩ := phaseCell (k:=1) (h:=h) (K:=1) (e:=e') (w:=window) G j Bp rp
    rfl rfl rfl (Nat.mul_one _).symm 1 rfl (Nat.coprime_one_right h)
    (fun p pp pd => (pp.not_dvd_one pd).elim) unit o.ask debt tr
  change c.x=x at cx
  have long := OriginalUniformCellGeometry.scalarWidth G Bp rp hp W0 aY direct tr j
  have wlo : r/4≤(window.len:ℝ)/c.x := by
    rw [cx]
    exact (by linarith only [rp] : r/4≤r/2).trans (G.cell j).2.2.1
  have whi : (window.len:ℝ)/c.x≤2*r := by rw [cx];exact (G.cell j).2.2.2.1
  have debtL : W/2048≤c.debt := by rw [cd];dsimp only [debt];linarith only [W0,aY]
  have cellRef (p : ℕ) (pp : 0<p) (pU : p≤2^e) :
      0<c.x ∧ rootScale N≤10*index e' c.x p ∧ index e' c.x p≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤dens e' c.x p := by
    obtain ⟨x0,_,lo,hi,d⟩ := axis.2 x p pp pU xmin xU
    simpa only [cx] using And.intro x0 (And.intro lo (And.intro hi d))
  have smallK : log ((1:ℕ):ℝ)≤10*Y := by rw [Nat.cast_one, log_one]; linarith only [Yp]
  have d1' : (1:ℝ)≤((n+2:ℕ):ℝ) := by simpa only [Nat.cast_add,Nat.cast_ofNat] using d1
  have dU' : ((n+2:ℕ):ℝ)≤2048*a := by simpa only [Nat.cast_add,Nat.cast_ofNat] using dU
  have wlo' : exp (-(printedMeshCost N 100 ((n+2:ℕ):ℝ)))/4≤(window.len:ℝ)/c.x := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using wlo
  have whi' : (window.len:ℝ)/c.x≤2*exp (-(printedMeshCost N 100 ((n+2:ℕ):ℝ))) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using whi
  have got := parameters e e' (n+2) h 1 1 window o c hp (by decide) hN (hp.trans_le hN)
    co Yl Yu d1' dU' pLog cellRef wlo' whi' smallK long debtL
  let u := index e' c.x o.edge
  obtain ⟨_,u8,⟨pars⟩⟩ := got
  have uf : a≤10*u := (cellRef o.edge o.edgeBounds.1 o.edgeBounds.2).2.1
  have sg : s ≤ smallScore N := le_of_not_gt fun v => good (Or.inl v)
  have sq : s∣DeterminantExceptions.modulus (IntegerPhaseDenominator.z N) h := Nat.gcd_dvd_right _ _
  have cellBound := scalar u Y (power 2048) 1 1 h 1 e' window c (by decide) hp u8 uf pars s sq sg
  dsimp only at cellBound
  rw [co,cx] at cellBound
  have cell_mem : m∈block X r i := by simpa only [G.outer,G.step] using mi
  have val : ((test o.ask).read m-score N n e' h X o.ask m)=
      PhysicalSignedPhase.proxy (test o.ask) x window.len h (IntegerPhaseDenominator.z N)
        (IntegerPhaseDenominator.U N 2) (correctedRef o.ask h x) s := by
    change (test o.ask).read m-SinglePointResidual.read o.ask h N (radialCount X r B') 2 X r m=_
    rw [JG,SinglePointResidual.onBlock o.ask h N G.grid.J 2 X r Xp.le rp m ⟨i,ij⟩ cell_mem]
    dsimp only [SinglePointResidual.atRadius,PhysicalPhaseBudget.residual]
    show (test o.ask).read m-((test o.ask).read m-_) = _
    rw [sub_sub_cancel]
    simp only [x,window,len,chart,G.outer,G.step,j,r,s]
  have closeLocal : |((test o.ask).read m-score N n e' h X o.ask m)-ref o.ask x h|≤δ*ref o.ask x h := by
    rw [val]
    exact cellBound
  let Z := ⌊X⌋₊
  have xZ : x≤Z := Nat.le_floor xU
  have logCap : log ((Z:ℝ)/x)≤(L N)^16 := by
    have x0 : 0<(x:ℝ) := Nat.cast_pos.mpr xp
    apply (log_le_iff_le_exp (div_pos (Nat.cast_pos.mpr (xp.trans_le xZ)) x0)).mpr
    apply (div_le_iff₀ x0).mpr
    apply (Nat.floor_le Xp.le).trans
    rw [mul_comm,←div_le_iff₀ (exp_pos ((L N)^16)),div_eq_mul_inv,←exp_neg]
    exact near'
  have each (p : ℕ) (pj : p∈parents o.ask h) :
      |dens e' x p-dens e' Z p|≤δ*dens e' Z p := by
    obtain ⟨pp,pU⟩ := o.parentBounds pj
    have outerNear : X/(2*(y:ℝ)^(256:ℝ))≤(Z:ℝ) := xmin.trans (Nat.cast_le.mpr xZ)
    obtain ⟨_,_,lo,hi,base⟩ := axis.2 Z p pp pU outerNear (Nat.floor_le Xp.le)
    have den :=  (axis.2 x p pp pU xmin xU).2.2.2.2
    have uU : index e' Z p≤20*a := hi.trans (by linarith only [a0])
    have uL : a≤20*index e' Z p := by linarith only [lo,a0]
    have YL : H N≤20*levelY e' := by
      change (47/50:ℝ)*H N≤Y at Yl
      change H N≤20*Y
      linarith only [Yl,H0]
    have YU : levelY e'≤20*workScale N := Yu.trans (by linarith only [W0])
    exact shifted e' Z x p xp xZ pp uL uU YL YU logCap
      ((exp_pos _).trans_le den) ((exp_pos _).trans_le base)
  have localNear : |ref o.ask x h-d|≤δ*d := by
    rw [show d=ref o.ask Z h by rfl,OriginalMainProxyRadial.expansion o.ask h x,
      OriginalMainProxyRadial.expansion o.ask h Z,←sum_sub_distrib,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro p pj
    have z := weights o.ask h p pj
    rw [←mul_sub,abs_mul,abs_of_nonneg z]
    exact (mul_le_mul_of_nonneg_left (each p pj) z).trans_eq (by ring)
  have δ0 : 0≤δ := div_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (by norm_num)
  have δ1 : δ≤1 := (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    ((rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)).trans (by norm_num))
  have d0 : 0≤d := refNonneg _ _ _
  have dll : ref o.ask x h≤2*d := by
    have b := (abs_le.mp localNear).2
    have q := mul_le_mul_of_nonneg_right δ1 d0
    linarith only [b,q]
  apply (abs_sub_le _ _ _).trans (add_le_add closeLocal localNear |>.trans ?_)
  calc
    _ ≤ δ*(2*d)+δ*d := add_le_add_left (mul_le_mul_of_nonneg_left dll δ0) _
    _ = 3*δ*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [δ,delta];linarith only [rpow_nonneg (zero_le_one.trans geo.1) (-(1/4:ℝ))]) d0


end Wave3GMainFloorTypical

#print axioms Wave3GMainFloorTypical.typical
