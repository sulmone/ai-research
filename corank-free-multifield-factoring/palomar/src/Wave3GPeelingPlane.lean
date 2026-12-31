/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GOrdinaryProfile
public import AuxiliaryPointDensity
public import PhysicalAuxiliaryBaseCenter
public import AuxiliaryOriginalPair
public import PhysicalLateMainLaw
import all AuxiliaryPointDensity
import all PhysicalAuxiliaryBaseCenter
import all AuxiliaryOriginalPair
import all PhysicalLateMainLaw

@[expose] public section

noncomputable section
namespace Wave3GPeelingPlane

open Filter Real Finset IntegerInputScales
open FifthOwnRationalPopulation (rootScale workScale workTop timeTop)
open AuxiliaryPrintedScales AuxiliaryPrintedEndpoint
open OriginalUniformSignedScales (levelY)
open scoped Topology Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

/-- The printed auxiliary Gaussian pays the full determinant charge
on both ordinary peeling axes. A bounded prime-root division does
not change the leading work exponent. -/
theorem spectralPrice {κ width cutoff cap : ℝ}
    (κ0 : 0<κ) (width0 : 0<width) (cut0 : 0<cutoff) (cut1 : cutoff≤1) (cap0 : 0<cap)
    (slack : (1/2:ℝ)≤15*κ*width-18/κ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0<q → q≤alphabet κ cap N →
      ∀ v : AuxiliaryOuterReferences.Site (height κ N) (alphabet κ width N),
      ∀ K : ℝ, 0<K → K≤8*(alphabet κ width N:ℝ)^2 →
        (workScale N+rootScale N*levelY (bits κ cutoff N))/10 ≤
          15*log (outer κ N q v.h v.b v.t)-33*log ((v.h:ℝ)*K) := by
  let α := 1/κ+κ*width
  let y := alphabet κ cutoff
  let V := alphabet κ width
  let M := height κ
  let lo N := (center κ width N-cost κ (cap+1) N)/workScale N
  let hi N := log (M N:ℝ)/workScale N + 3*(log (V N:ℝ)/workScale N)+log 8/workScale N
  have low : Tendsto lo atTop (𝓝 α) := by
    have h := (centerScale κ width κ0 width0).sub (costScale κ (cap+1) κ0)
    rw [sub_zero] at h
    exact h.congr (fun N => by dsimp only [lo]; rw [sub_div])
  have zeroLog : Tendsto (fun N => log 8/workScale N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using workTop.inv_tendsto_atTop.const_mul (log 8)
  have wh := ((heightScale κ κ0).add ((AuxiliaryCroppedDensity.cutoffWork κ width κ0 width0).const_mul 3)).add zeroLog
  simp only [mul_zero, add_zero] at wh
  have high : Tendsto hi atTop (𝓝 (1/κ)) := wh
  have yLim := alphabetScale κ cutoff κ0 cut0
  have ledger := ((low.const_mul 15).sub (high.const_mul 33)).sub
    (((tendsto_const_nhds (x:= (1:ℝ))).add yLim).div_const 10)
  have positive : 0 < 15*α-33*(1/κ)-(1+cutoff)/10 := by
    dsimp only [α]
    rw [show 15*(1/κ+κ*width)-33*(1/κ)=15*κ*width-18/κ by ring]
    linarith only [slack,cut1]
  filter_upwards [ledger.eventually (lt_mem_nhds positive),
    AuxiliaryPointDensity.cap κ cap κ0 cap0,
    workTop.eventually_gt_atTop 0, timeTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℕ), (AuxiliaryFieldGeometry.heightTop κ κ0).eventually_gt_atTop 0]
    with N paid caps Wp Hp Np Mp
  intro q qp qHi v K Kp KHi
  have pLog : log ((1:ℕ):ℝ)≤(cap+1)*H N := by
    simpa only [Nat.cast_one,log_one] using mul_nonneg (by linarith only [cap0] : 0≤cap+1) Hp.le
  obtain ⟨Xpos,Xdist⟩ := endpoint Np Mp qp (by decide : 0<(1:ℕ)) v.pos v.low
    (by exact_mod_cast v.high) v.left v.right v.t0 v.t1 (caps q qp qHi) pLog
  have lower : center κ width N-cost κ (cap+1) N≤log (outer κ N q v.h v.b v.t) := by
    rw [Nat.cast_one,div_one] at Xdist
    linarith only [(abs_le.mp Xdist).1]
  have mPos : 0<(M N:ℝ) := Nat.cast_pos.mpr Mp
  have vPos : 0<(V N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hPos : 0<(v.h:ℝ) := Nat.cast_pos.mpr v.pos
  have hUp : log (v.h:ℝ)≤log (M N:ℝ)+log (V N:ℝ) := by
    rw [←log_mul mPos.ne' vPos.ne']
    exact log_le_log hPos (by exact_mod_cast v.high)
  have kUp : log K≤log 8+2*log (V N:ℝ) := by
    have h := log_le_log Kp KHi
    change _ ≤ log (8*(V N:ℝ)^2) at h
    rw [log_mul (by norm_num) (pow_ne_zero _ vPos.ne'),log_pow,Nat.cast_ofNat] at h
    exact h
  have upper : log ((v.h:ℝ)*K)≤log (M N:ℝ)+3*log (V N:ℝ)+log 8 := by
    rw [log_mul hPos.ne' Kp.ne']
    linarith only [hUp,kUp]
  change 0 < 15*lo N-33*hi N-(1+log (y N:ℝ)/H N)/10 at paid
  have p := mul_lt_mul_of_pos_right paid Wp
  rw [zero_mul] at p
  have Id : (15*lo N-33*hi N-(1+log (y N:ℝ)/H N)/10)*workScale N =
      15*(center κ width N-cost κ (cap+1) N)-
        33*(log (M N:ℝ)+3*log (V N:ℝ)+log 8)-
        (workScale N+rootScale N*levelY (bits κ cutoff N))/10 := by
    change _ = 15*(center κ width N-cost κ (cap+1) N)-
      33*(log (M N:ℝ)+3*log (V N:ℝ)+log 8)-(workScale N+rootScale N*log (y N:ℝ))/10
    have hW : workScale N=rootScale N*H N := rfl
    have r0 : 0<rootScale N := pos_of_mul_pos_left (show 0<rootScale N*H N from Wp) Hp.le
    dsimp only [lo,hi]
    rw [hW]
    field_simp [r0.ne',Hp.ne']
  rw [Id] at p
  linarith only [p,lower,upper]


open FifthIncoming FifthChildAlgebra PhysicalPointTest
open BinaryCoefficientLaw CoefficientPhaseLattice PhysicalCoefficientGrid

/-- The ordinary positive pair bound at the genuine requested cutoff and
fixed address. The optional prime conditions the original coefficient
law on a modular root, so each marked evaluation is divided by that
prime before applying its ordinary test. -/
theorem idealPair (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {κ width cutoff cap : ℝ} (κ0 : 0<κ) (κ2 : κ<2) (width0 : 0<width)
    (cut0 : (1/2:ℝ)<cutoff) (cut1 : cutoff≤1) (cap0 : 0<cap)
    (box : width<2*cutoff) (loss : 1/κ+κ*width<3*cutoff)
    (slack : (1/2:ℝ)≤15*κ*width-18/κ) :
    ∀ᶠ N : ℕ in atTop, ∀ (n q y Q r : ℕ) (c e : ℕ → ℤ) (s : ZMod q)
      (v w : ℕ × ℕ),
      n+2=ActualFieldDegree.degree κ N → (q=1 ∨ q.Prime ∧ 2<q) →
      q≤alphabet κ cap N → (q=1 ∨ admissible q Q r s) →
      Q∈fieldPrimes (height κ N) → r∈offsets (height κ N) →
      PointData q y (height κ N) (alphabet κ width N) Q r s v →
      PointData q y (height κ N) (alphabet κ width N) Q r s w → v≠w →
      FifthBaseCenter.homogeneous c (ActualFieldDegree.degree κ N) (r:ℤ) (Q:ℤ)=N →
      (∀ j : ℕ,0<j → j≤ActualFieldDegree.degree κ N → |(c j:ℝ)|≤(Q:ℝ)/2) →
      (∀ j,0≤e j ∧ e j≤1) →
      let f := FifthSourcePairCase.fixed n Q r c e
      IsCoprime (FieldIncidences.evaluation f v) (FifthSourceUnit.step Q r v) →
      IsCoprime (FieldIncidences.evaluation f w) (FifthSourceUnit.step Q r w) →
      let dv := FixedContentBand.dens (bits κ cutoff N)
        ⌊AuxiliaryPointDensity.radius κ N q Q r v⌋₊ 1
      let dw := FixedContentBand.dens (bits κ cutoff N)
        ⌊AuxiliaryPointDensity.radius κ N q Q r w⌋₊ 1
      let U := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
      let test := ScalarPopulations.ordinary (alphabet κ cutoff N)
      let obs z x := test (FifthChildPointCase.value q Q r f z x)
      exp (-H N)≤dv ∧ exp (-H N)≤dw ∧
      |AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s
        (fun x => obs v x * obs w x)|≤8*(U^2+2)*dv*dw ∧
      |AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s (obs v)|≤8*(U*(2*(N.size:ℝ)+3)+2)*dv := by
  let S := Wave3GOrdinaryProfile.profile κ width cutoff cap
  have valid := Wave3GOrdinaryProfile.latticeScales (cap:=cap) κ0 κ2 width0 cut0
  have rowBounds := Wave3GOrdinaryProfile.rowBounds rh κ0 κ2 width0 cut0 cut1 cap0 box loss
  have volume := Wave3GPositivePlane.positivePair rh grh S valid rowBounds 1 zero_lt_one
  filter_upwards [volume,PhysicalAuxiliaryLatticeTail.flat κ width κ0 width0,
    PhysicalAuxiliaryBaseCenter.center κ κ0 κ2,
    spectralPrice κ0 width0 ((by norm_num : (0:ℝ)<1/2).trans cut0) cut1 cap0 slack]
    with N pair flat centered spectral
  intro n q y Q r c e s v w degree condition capQ admiss hQ hr vv ww distinct anchor digits coeff f unitV unitW
    dv dw U scalar obs
  let V := alphabet κ width N
  let M := height κ N
  have qp : 0<q := condition.elim (fun eq => eq ▸ Nat.one_pos) (fun h => h.1.pos)
  obtain ⟨g,av,bv,aw,bw,gs,gV⟩ := actualGeometry vv ww distinct flat.1 flat.2
  have left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ)) := Prod.ext av bv
  have right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)) := Prod.ext aw bw
  have anchorData : ∃(root : Root g n) (input : Input g n root), root.q=(q:ℤ) ∧
      input.F=FieldIncidences.evaluation f v ∧ input.F'=FieldIncidences.evaluation f w ∧
      input.h=FifthSourceUnit.step Q r v ∧ input.h'=FifthSourceUnit.step Q r w := by
    rcases condition with eq|⟨pr,q2⟩
    · let root := FifthSourcePairCase.ownRoot g n
      let x := FieldIncidences.evaluation f v
      let z := FieldIncidences.evaluation f w
      have bp : 0<g.b := bv ▸ Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt vv.below)
      have Bp : 0<g.B := bw ▸ Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt ww.below)
      let input : Input g n root := ⟨bp,Bp,x,z,FifthSourceUnit.step Q r v,FifthSourceUnit.step Q r w,
        stepPositive vv,stepPositive ww,x,z,by
          simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.left,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous],by
          simp [root,FifthSourcePairCase.ownRoot,CoefficientPhaseLattice.right,ScalarCoefficientPlane.target,EvaluationPlane.homogeneous]⟩
      exact ⟨root,input,by rw [eq];rfl,rfl,rfl,rfl,rfl⟩
    · let primeFact : Fact q.Prime := ⟨pr⟩
      obtain ⟨root,input,rq,ev,ew,hv',hw',_⟩ := FifthChildAnyModulus.commonRootInput f
        q2 s (admiss.resolve_left pr.ne_one) vv ww g left right
      exact ⟨root,input,rq,ev,ew,hv',hw'⟩
  obtain ⟨root,input,rq,ev,ew,hv,hw⟩ := anchorData
  let K := MainInternalSpectralPair.price g n root
  have kp : 0<K := div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (kNonzero g n root)))
    (PhysicalPairOmission.angles g n).1
  have qpos : 1≤(root.q.natAbs:ℝ) := Nat.one_le_cast.mpr (Int.natAbs_pos.mpr root.qpos.ne')
  have bound : K≤8*(V:ℝ)^2 := (FifthChildPairAtSearch.period vv ww distinct g root av bv aw bw).trans
    (div_le_self (by positivity) qpos)
  have qr : root.q.natAbs=q := by rw [rq]; rfl
  obtain ⟨bvL,v0,v1⟩ := FifthChildPairAtSearch.strip vv
  obtain ⟨bwL,w0,w1⟩ := FifthChildPairAtSearch.strip ww
  have bvU : v.2≤V := FifthIncoming.denominatorLe vv.denominator
  have bwU : w.2≤V := FifthIncoming.denominatorLe ww.denominator
  have gv : (g.a:ℝ)/g.b=(v.1:ℝ)/v.2 := by rw [av,bv]; rfl
  have gw : (g.A:ℝ)/g.B=(w.1:ℝ)/w.2 := by rw [aw,bw]; rfl
  let z := PhysicalPairOmission.zeroTag g n root
  let x := X g n root input z
  let y' := Y g n root input z
  have xv : 8*(N.size:ℝ)^11*x.width = AuxiliaryPointDensity.radius κ N q Q r v := by
    have h := (PhysicalPairedVolume.leftAxisRadius S N n g root input z degree gs).1
    rw [PhysicalPairedVolume.extent,qr,hv,gv,bv,Int.natAbs_natCast] at h
    exact h.symm
  have yw : 8*(N.size:ℝ)^11*y'.width = AuxiliaryPointDensity.radius κ N q Q r w := by
    have h := (PhysicalPairedVolume.rightAxisRadius S N n g root input z degree gs).1
    rw [PhysicalPairedVolume.extent,qr,hw,gw,bw,Int.natAbs_natCast] at h
    exact h.symm
  have xv' : 8*(N.size:ℝ)^11*(X g n root input (PhysicalPairOmission.zeroTag g n root)).width =
      AuxiliaryPointDensity.radius κ N q Q r v := xv
  have yw' : 8*(N.size:ℝ)^11*(Y g n root input (PhysicalPairOmission.zeroTag g n root)).width =
      AuxiliaryPointDensity.radius κ N q Q r w := yw
  have xc : |x.center|≤8*(N.size:ℝ)^11*x.width/2 := by
    rw [xv]
    change |(input.F:ℝ)/root.q|≤_
    rw [rq,ev,Int.cast_natCast,FifthSourcePairCase.evaluate,degree]
    exact centered q y V Q r c e s v qp hQ hr vv anchor digits coeff
  have yc : |y'.center|≤8*(N.size:ℝ)^11*y'.width/2 := by
    rw [yw]
    change |(input.F':ℝ)/root.q|≤_
    rw [rq,ew,Int.cast_natCast,FifthSourcePairCase.evaluate,degree]
    exact centered q y V Q r c e s w qp hQ hr ww anchor digits coeff
  have vu : input.h.natAbs.Coprime input.x.natAbs :=
    FifthSourceUnit.dividedUnit input.base₁ (by rw [ev,hv];exact unitV)
  have wu : input.h'.natAbs.Coprime input.y.natAbs :=
    FifthSourceUnit.dividedUnit input.base₂ (by rw [ew,hw];exact unitW)
  have hVL := AuxiliaryOriginalPair.stepLower vv
  have hWL := AuxiliaryOriginalPair.stepLower ww
  have hVU := stepBound vv
  have hWU := stepBound ww
  let vSite : AuxiliaryOuterReferences.Site M V :=
    ⟨_,v.2,_,Int.natAbs_pos.mpr (stepPositive vv).ne', hVL,hVU,bvL,bvU,v0,v1.trans (by norm_num)⟩
  let wSite : AuxiliaryOuterReferences.Site M V :=
    ⟨_,w.2,_,Int.natAbs_pos.mpr (stepPositive ww).ne', hWL,hWU,bwL,bwU,w0,w1.trans (by norm_num)⟩
  have costV := spectral q qp capQ vSite K kp bound
  have costW := spectral q qp capQ wSite K kp bound
  let o : OriginalMainCalibration.Mode (S.parent N) (S.child N) 1 zero_lt_one := .ordinary
  obtain ⟨dvL,dwL,out,one⟩ := pair g n root input degree gs gV (qr ▸ capQ) vu wu
    (by simpa only [S,Wave3GOrdinaryProfile.profile,bv,Int.cast_natCast] using bvL) (by simpa only [S,Wave3GOrdinaryProfile.profile,bw,Int.cast_natCast] using bwL)
    (by simpa only [S,Wave3GOrdinaryProfile.profile,hv] using hVL) (by simpa only [S,Wave3GOrdinaryProfile.profile,hw] using hWL)
    (by simpa only [S,Wave3GOrdinaryProfile.profile,hv] using hVU) (by simpa only [S,Wave3GOrdinaryProfile.profile,hw] using hWU) (gv ▸ v0) (gv ▸ v1) (gw ▸ w0) (gw ▸ w1)
    xc yc
    (fun P Pp Ph => by
      change P≤1 at Ph
      obtain rfl : P=1 := le_antisymm Ph Pp
      simpa only [xv',hv,Nat.cast_one,log_one,mul_zero,sub_zero,S,Wave3GOrdinaryProfile.profile,
        vSite,K,AuxiliaryPointDensity.radius] using costV)
    (fun P Pp Ph => by
      change P≤1 at Ph
      obtain rfl : P=1 := le_antisymm Ph Pp
      simpa only [yw',hw,Nat.cast_one,log_one,mul_zero,sub_zero,S,Wave3GOrdinaryProfile.profile,
        wSite,K,AuxiliaryPointDensity.radius] using costW)
    o o
  have same (test test' : ℕ → ℝ) := PhysicalLateMainLaw.plane f s vv g root input av bv aw bw rq ev ew hv hw
    condition admiss test test'
  rw [gs] at same
  have eq (test test' : ℕ → ℝ) :
      AuxiliaryFiniteTransfer.ideal (Q:=Q) (r:=r) N f s (fun a =>
        test (FifthChildPointCase.value q Q r f v a)*test' (FifthChildPointCase.value q Q r f w a)) =
        FibreWeights.conditioned (CoefficientLaw.raw g.σ) (target (n:=n) g) (allowed g n root)
          (CoefficientCellLaw.tests g n root input test test') := by
    rw [gs]
    exact same test test'
  have testEq : (PhysicalPointTest.test o.ask).read = scalar := rfl
  rw [testEq,←eq] at out
  rw [testEq,←eq] at one
  simp only [mul_one] at one
  simp only [xv',yw',S,Wave3GOrdinaryProfile.profile,o,OriginalMainCalibration.Mode.ask,
    PhysicalPointTest.ref] at dvL dwL out one
  exact ⟨dvL,dwL,out,one⟩

end Wave3GPeelingPlane

#print axioms Wave3GPeelingPlane.spectralPrice
#print axioms Wave3GPeelingPlane.idealPair
