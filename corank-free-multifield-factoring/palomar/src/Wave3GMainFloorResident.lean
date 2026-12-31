/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorMean
public import Wave3GMainFloorRef
public import Wave3GMainFloorVariance
public import Wave3GMainFloorResidentTail
public import Wave3GMainFloorTypical
public import Wave3GMainTerminalTape
import all MainRoutedOwnTail

@[expose] public section

noncomputable section
namespace Wave3GMainFloorResident

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation FifthChildAlgebra AuxiliaryPrintedScales
open OriginalSignedRootTape OriginalUniformSignedScales OriginalMainCalibration PhysicalPointTest
open FiniteExpectation FifthChildPointCase
open Wave3GPrivateTenMainInputs (base degree sigma width top)
open Wave3GMainRetimedSite (siteOf radius)
open Wave3GMainFloorSquare (testValue weightScore)
open Wave3GMainFloorVariance (relativeFactor varianceFactor)
open Wave3GMainWidenedRoom (searchWidth)
open TenScreenSchedule (delta_10 A_10)
open scoped Classical Topology BigOperators

open private centeredSum from MainRoutedOwnTail

open private prices from MainRoutedOwnTail

set_option maxRecDepth 17900
set_option maxHeartbeats 15500000

/-- The last active Main call retains a large smooth population on
its actual fixed marked field. Its input is the reached rational
cardinality and a thin-cell bound at this same physical address. -/
theorem resident (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (blo : A_10 ≤ (B:ℝ)) (bhi : (B:ℝ) ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q Q r : ℕ} [Fact q.Prime],
    n+2=degree N → 2 < q → q ≤ 2^topBits N →
    alphabet delta_10 (47/50) N ≤ q → log (q:ℝ) ≤ (97/100:ℝ)*H N →
    let M := height delta_10 N
    let V := alphabet delta_10 (searchWidth (B:ℝ)) N
    let y := alphabet delta_10 1000 N
    let e := base N B
    let J := (mesh N:ℝ)
    let m := childReference q y M V
    V ≤ width N B (top N) → V ≤ 3*M/4 →
    Q∈fieldPrimes M → r∈offsets M →
    (∀ l : ℕ,l.Prime → l ≤ y → ¬l∣N) →
    ∀ (s : ZMod q),admissible q Q r s →
    let S := childBox q y M V Q r s
    m/2 ≤ (S.card:ℝ) →
    ((FifthChildSlopeGrid.pairSet (mesh N) S).card:ℝ) ≤ Wave3GMainFloorCloseCells.constant*m^2/sqrt J →
    ∀ {g : Polynomial (ZMod 2)},Irreducible g → g.Monic → g.natDegree=n+2 →
    ∀ (family : BaseFamily N n M g) (large : 64 ≤ N.size),
    let f := family.form Q r
    let E := FifthChildRootLaw.event (Q:=Q) (r:=r) f s
    let L := Wave3GMainTerminalTape.tape B N large E
    let h := fun v => (FifthSourceUnit.step Q r v).natAbs
    let X := fun v => radius B N n q (h v) v
    let d := fun v => FixedContentBand.dens e ⌊X v⌋₊ 1
    let D₀ := ∑v∈S,d v
    let Z := fun xs=>∑v∈S,testValue B N n q Q r f v (PhysicalFiniteSampler.decode (n+2) xs)
    exp (H N/1000)/(2*relativeFactor) ≤ D₀ ∧
    L.prob (fun xs=>Z xs < D₀/2) ≤ 72*varianceFactor*(D N)^(-7*IntegerInputScales.B N) := by
  let δ := delta_10
  let w := searchWidth (B:ℝ)
  let VV := alphabet δ w
  have δp : 0<δ := by norm_num [δ,delta_10]
  have bp : (0:ℝ) < B := (by norm_num [A_10] : 0 < A_10).trans_le blo
  have wp : 0 < w := by unfold w searchWidth; positivity
  have wlo : (B:ℝ)+9/1000 ≤ w := by unfold w searchWidth; linarith
  have whi : w ≤ (B:ℝ)+13/1000 := by unfold w searchWidth; linarith
  have vscale := alphabetScale δ w δp wp
  have refFloor := Stage2RelaxedCarrier.relaxed_reference_floor rh
    (d:=δ) (W:=w) (dA:=δ) (A:=1000) (dP:=δ) (P:=1) (dQ:=δ) (Q:=47/50) (Z:=97/100) (ε:=1/1000)
    δp wp δp (by norm_num) δp (by norm_num) δp (by norm_num) (by norm_num) (by norm_num [δ,delta_10])
  filter_upwards [Wave3GMainFloorMean.floor rh blo bhi,Wave3GMainFloorRef.compare rh blo bhi wlo whi
    (by norm_num : (0:ℝ) ≤ 97/100) VV vscale,
    Wave3GMainFloorAxes.axes rh blo bhi wlo whi (by norm_num : (0:ℝ) ≤ 97/100) VV vscale,
    Wave3GMainFloorSquare.conditional rh grh blo bhi wlo whi (by norm_num : (0:ℝ) ≤ 97/100) VV vscale,
    Wave3GMainFloorVariance.reserve,Wave3GMainRetimedCenter.centered bp,
    Wave3GMainFloorProxy.cap rh 1 zero_lt_one,Wave3GMainFloorTypical.typical rh grh 1 zero_lt_one,
    Wave3GMainRetimedScalarTape.marked,OriginalMainLocalCount.scalarPrices,prices,refFloor,
    (ActualFieldDegree.scale δp).1.eventually (gt_mem_nhds (by norm_num [δ,delta_10] : δ < 1)),
    Dtop.eventually_ge_atTop (64^4:ℝ),timeTop.eventually_gt_atTop 0,
    scaleTop.eventually_ge_atTop 2,eventually_gt_atTop (0:ℕ),geometry]
    with N floor compare axis square variance center proxy typical exceptions cap prices ref fit bigD Hp scale Np geo
  intro n q Q r prime deg q2 qt qMin qCap M V y e J m widthCap widthPrime hQ hr rough s adm S card near
    g irr mon bd family large f E L h X d D₀ Z
  let η := (D N)^(-7*IntegerInputScales.B N)
  let F := fun v x=>weightScore B N n q Q r f v x
  let Y := fun v x=>testValue B N n q Q r f v x
  let R := fun x=>∑v∈S,F v x
  let U := fun x=>∑v∈S,(Y v x-F v x)
  let Bad := fun v x=>OriginalMainScalarTypical.bad N (h v) (X v) (value q Q r f v x)
  let C := MainRoutedOwnCenter.cap N
  let W := fun x=>(C+1)*(∑v∈S,d v*(if Bad v x then 1 else 0))
  let o : Mode e e 1 zero_lt_one := .ordinary
  let ε := varianceFactor*η
  have qp := (Fact.out : q.Prime).pos
  have m0 : 0 < m := by
    have a := ref q 1 (by decide) (Nat.pow_pos (by decide)) (Or.inr ⟨Fact.out,qMin⟩)
      (by simpa only [Nat.cast_one,log_one,zero_add] using qCap)
    rw [←Wave3GMainFloorRational.reference (Fact.out : q.Prime)] at a
    exact (exp_pos _).trans_le a
  have count : 0<(S.card:ℝ) := (half_pos m0).trans_le card
  obtain ⟨v₀,hv₀⟩ := card_pos.mp (Nat.cast_pos.mp count)
  have p (v : ℕ×ℕ) (hv : v∈S) : PointData q y M V Q r s v := pointData s hQ hr hv
  let b := relativeFactor*d v₀
  have Fp : 0 < relativeFactor := exp_pos _
  have F1 : 1 ≤ relativeFactor := one_le_exp (by norm_num)
  have Vp : 0 < V := Nat.pow_pos (by decide)
  have point (v : ℕ×ℕ) (hv : v∈S) := axis n q (h v) v deg qp (siteOf (p v hv)).pos Vp qCap
    (siteOf (p v hv)).low (siteOf (p v hv)).high (siteOf (p v hv)).left (siteOf (p v hv)).right (p v hv).below.le
  have bp' : 0 < b := mul_pos Fp ((exp_pos _).trans_le (point v₀ hv₀).2.2.2.2.2.2.2.2.2.2.1)
  have upper (v : ℕ×ℕ) (hv : v∈S) : d v ≤ b := compare deg qp qCap (p v₀ hv₀) (p v hv)
  have lower (v : ℕ×ℕ) (hv : v∈S) : b ≤ relativeFactor^2*d v := by
    have c : d v₀ ≤ relativeFactor*d v := compare deg qp qCap (p v hv) (p v₀ hv₀)
    exact (mul_le_mul_of_nonneg_left c Fp.le).trans_eq (by rw [pow_two];ring)
  have md : exp (H N/1000) ≤ m*d v₀ := by
    rw [show H N/1000=(1/1000:ℝ)*H N by ring]
    exact floor deg qMin qCap (p v₀ hv₀)
  have mb : exp ((1/1000:ℝ)*H N) ≤ m*b := by
    rw [show (1/1000:ℝ)*H N=H N/1000 by ring]
    apply md.trans
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (refNonneg o.ask ⌊X v₀⌋₊ (h v₀)) F1) m0.le
  obtain ⟨Ap,pay⟩ := variance S m b d m0 bp' card mb lower near
  obtain ⟨mass,_,sq⟩ := square y deg q2 qt qCap widthCap widthPrime rough Q hQ r hr s adm irr mon bd family b bp'.le upper
  have signed : finiteMean N.size (sigma N B) E (fun x=>(R x)^2) ≤ ε*D₀^2 := sq.trans pay
  have YW : IntegerInputScales.H N ≤ workScale N := le_mul_of_one_le_left Hp.le (one_le_rpow geo.1 (by norm_num))
  have rp : 0 < rootScale N := by linarith only [scale]
  have dU : (n:ℝ)+2 ≤ 2048*rootScale N := by
    have t := ((div_lt_one rp).mp fit).le
    have eq : (n:ℝ)+2=(degree N:ℝ) := by exact_mod_cast deg
    rw [eq]
    exact t.trans (by linarith only [scale])
  have per (v : ℕ×ℕ) (hv : v∈S) :
      (∀ x,0 ≤ Y v x-F v x ∧ Y v x-F v x ≤ C*d v ∧
        (¬Bad v x → |Y v x-F v x-d v| ≤ d v/64)) ∧
      finiteMean N.size (sigma N B) E (fun x=>if Bad v x then 1 else 0) ≤ 53*exp (-OriginalMainScalarBad.rate N) := by
    obtain ⟨yl,yh,xlo,_,hlo,xp,_,logWidth,crop,ax,_⟩ := point v hv
    have logN := rootIdentity geo.1 geo.2.1
    have m := mul_le_mul_of_nonneg_right scale (Hp.le.trans YW)
    have hn : h v ≤ N := Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr (siteOf (p v hv)).pos)
      (Nat.cast_pos.mpr Np)).mp (hlo.trans (by linarith only [m,logN,YW,Hp])))
    have plog (k : ℕ) (kp : 0 < k) (ke : k ≤ 2^e) : log (k:ℝ) ≤ 7*levelY e :=
      (log_le_log (Nat.cast_pos.mpr kp) (Nat.cast_le.mpr ke)).trans (by
        change levelY e ≤ 7*levelY e
        linarith only [yl,Hp])
    have y := mul_le_mul_of_nonneg_left yh rp.le
    change rootScale N*levelY e ≤ workScale N at y
    have p₁ : PhysicalProgressionMargin.parent (test o.ask)=1 := rfl
    have spec : (workScale N+rootScale N*levelY e)/10 ≤ 15*log (X v)-33*log (h v:ℝ)-15*log (PhysicalProgressionMargin.parent (test o.ask):ℝ) := by
      rw [p₁,Nat.cast_one,log_one,mul_zero,sub_zero]
      linarith only [y,xlo,hlo,YW,Hp]
    have small : (D N)^(-(1/4:ℝ)) ≤ 1/64 := by
      rw [rpow_neg (zero_le_one.trans geo.1),
        inv_le_comm₀ (rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _) (by norm_num : (0:ℝ) < 1/64)]
      norm_num only [one_div,inv_inv]
      calc
        (64:ℝ) = ((64:ℝ)^4)^(1/4:ℝ) := by
          rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ) ≤ 64)]
          norm_num
        _ ≤ _ := rpow_le_rpow (by positivity) bigD (by norm_num)
    refine ⟨?_,?_⟩
    · intro x
      have u := proxy n e e (h v) (X v) o (siteOf (p v hv)).pos xp yl (yh.trans YW) crop ax (value q Q r f v x)
      have t := typical n e e (h v) (X v) o (siteOf (p v hv)).pos hn xp dU yl (yh.trans YW)
        logWidth plog spec ax (value q Q r f v x)
      refine ⟨u.2.1,u.2.2.trans (mul_le_mul_of_nonneg_right (cap.2.2 _ hn) (refNonneg _ _ _)),?_⟩
      intro good
      have d0 : 0 ≤ d v := refNonneg o.ask ⌊X v⌋₊ (h v)
      have bound : |Y v x-F v x-d v| ≤ (D N)^(-(1/4:ℝ))*d v := t good
      exact bound.trans ((mul_le_mul_of_nonneg_right small d0).trans_eq (by ring))
    · let root := FifthChildAnyModulus.scalarRoot f q2 adm (p v hv)
      let T := PhysicalScalarException.width root (FifthSourceIdealPair.scalarWidth n v (sigma N B:ℝ))
      have rh : root.h.natAbs=h v := Wave3GMainRetimedSite.stepAbs Q r v
      have eq : 8*(N.size:ℝ)^11*T=X v := by
        unfold T PhysicalScalarException.width X radius PhysicalOuterSpan.axis FifthSourceIdealPair.scalarWidth
        rw [←Int.cast_abs,←Nat.cast_natAbs,rh,show root.q=(q:ℤ) from rfl,Int.cast_natCast,
          show n+2-1=n+1 by omega]
        ring
      have margin : workScale N/150 ≤ log (X v)-log (h v:ℝ) := by linarith only [xlo,hlo,YW,Hp]
      have cV := center deg qp hQ hr family (p v hv)
      have c : |(root.F:ℝ)/root.q| ≤ X v/2 := by
        change |(FieldIncidences.evaluation f v:ℝ)/(q:ℝ)| ≤ _
        exact cV
      have e₁ := exceptions (B:=B) deg q2 qt s adm f v (p v hv) ((siteOf (p v hv)).right.trans widthCap)
      dsimp only at e₁
      rw [show 8*(N.size:ℝ)^11*PhysicalScalarException.width (FifthChildAnyModulus.scalarRoot f q2 adm (p v hv))
        (FifthSourceIdealPair.scalarWidth n v (sigma N B:ℝ))=X v from eq,
        show (FifthChildAnyModulus.scalarRoot f q2 adm (p v hv)).h.natAbs=h v from rh] at e₁
      exact (e₁ xp margin c).2
  have d0 (v : ℕ×ℕ) : 0 ≤ d v := refNonneg o.ask ⌊X v⌋₊ (h v)
  have C0 : 0 ≤ C := rpow_nonneg (zero_le_one.trans geo.1) _
  have capBad : (C+1)*(53*exp (-OriginalMainScalarBad.rate N)) ≤ 2*η := by
    have h : 53*exp (-OriginalMainScalarBad.rate N) ≤ 2*MainRoutedOwnPoint.rate N := by
      unfold MainRoutedOwnPoint.rate
      linarith only [exp_pos (-OriginalMainScalarBad.rate N),exp_pos (-((N.size:ℝ)^10))]
    have k := mul_le_mul_of_nonneg_left h (show 0 ≤ C+1 by linarith only [C0])
    have q := mul_le_mul_of_nonneg_left prices.2.2.1 (by norm_num : (0:ℝ) ≤ 2)
    exact k.trans ((by ring : (C+1)*(2*MainRoutedOwnPoint.rate N)=2*((C+1)*MainRoutedOwnPoint.rate N)).le.trans q)
  have Wmean : finiteMean N.size (sigma N B) E W ≤ 2*η*D₀ := by
    unfold W
    rw [OriginalUniformBandMix.rootMeanScale,OriginalUniformBandMix.rootMeanSum]
    have a : ∑v∈S, finiteMean N.size (sigma N B) E (fun x=>d v*(if Bad v x then (1:ℝ) else 0)) ≤ ∑v∈S,(53*exp (-OriginalMainScalarBad.rate N))*d v := by
      apply sum_le_sum
      intro v hv
      rw [OriginalUniformBandMix.rootMeanScale]
      exact (mul_le_mul_of_nonneg_left (per v hv).2 (d0 v)).trans_eq (by ring)
    apply (mul_le_mul_of_nonneg_left a (by linarith only [C0])).trans
    rw [←mul_sum,←mul_assoc]
    exact mul_le_mul_of_nonneg_right capBad Ap.le
  have ApFloor : exp (H N/1000)/(2*relativeFactor) ≤ D₀ := by
    have t := sum_le_sum (s:=S) lower
    have s : (S.card:ℝ)*b ≤ relativeFactor^2*D₀ := by
      simpa only [sum_const,nsmul_eq_mul,←mul_sum] using t
    have r := mul_le_mul_of_nonneg_right card bp'.le
    apply (div_le_iff₀ (show 0 < 2*relativeFactor by positivity)).mpr
    have a := mul_le_mul_of_nonneg_left md Fp.le
    have c : relativeFactor*exp (H N/1000) ≤ 2*(S.card:ℝ)*b := by
      change (m/2)*b ≤ (S.card:ℝ)*b at r
      unfold b at r ⊢
      nlinarith only [a,r]
    have charged : relativeFactor*exp (H N/1000) ≤ relativeFactor*(D₀*(2*relativeFactor)) := by
      calc
        _ ≤ 2*(S.card:ℝ)*b := c
        _ ≤ 2*(relativeFactor^2*D₀) := by
          have a := mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ)≤2)
          rwa [←mul_assoc] at a
        _ = _ := by ring
    exact (mul_le_mul_iff_right₀ Fp).mp charged
  have ε0 : 0 ≤ ε := by unfold ε varianceFactor Wave3GMainFloorCloseCells.constant; positivity
  have e2 : 2*η ≤ ε := by
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (zero_le_one.trans geo.1) _)
    unfold varianceFactor
    have f : 1 ≤ relativeFactor^4 := one_le_pow₀ F1
    have p : 2 ≤ 5+4*Wave3GMainFloorCloseCells.constant := by unfold Wave3GMainFloorCloseCells.constant; norm_num
    exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) f).trans (mul_le_mul_of_nonneg_right p (zero_le_one.trans f))
  have trans (F₀ : (Fin (n+2)→ℤ)→ℝ) :
      L.mean (fun xs=>F₀ (PhysicalFiniteSampler.decode (n+2) xs))=finiteMean N.size (sigma N B) E F₀ := by
    rw [←Wave3GMainTerminalTape.actual_mean B N large E mass F₀]
    apply L.congr
    intro xs hx
    exact (ite_eq_left (Wave3GMainTerminalTape.supported_of_mass B N large E mass xs hx).1).symm
  refine ⟨ApFloor,?_⟩
  rw [mul_assoc 72 varianceFactor ((D N)^(-7*IntegerInputScales.B N))]
  change L.prob (fun xs => Z xs < D₀/2)≤72*ε
  apply Wave3GMainFloorResidentTail.tail L Z
    (fun xs=>U (PhysicalFiniteSampler.decode (n+2) xs)) (fun xs=>R (PhysicalFiniteSampler.decode (n+2) xs))
    (fun xs=>W (PhysicalFiniteSampler.decode (n+2) xs)) D₀ ε Ap ε0
  · intro xs _
    unfold Z U R
    rw [sum_sub_distrib,sub_add_cancel]
  · intro xs _
    have close := centeredSum S
      (fun v=>Y v (PhysicalFiniteSampler.decode (n+2) xs)-F v (PhysicalFiniteSampler.decode (n+2) xs)) d
      (fun v=>Bad v (PhysicalFiniteSampler.decode (n+2) xs)) C C0 (fun v _=>d0 v)
      (fun v hv=>(per v hv).1 _)
    have h := (abs_le.mp close).1
    change -(D₀/64+W (PhysicalFiniteSampler.decode (n+2) xs)) ≤ U (PhysicalFiniteSampler.decode (n+2) xs)-D₀ at h
    linarith only [h]
  · intro xs _
    unfold W
    exact mul_nonneg (by linarith only [C0]) (sum_nonneg (fun v _=>mul_nonneg (d0 v) (by split <;> norm_num)))
  · rw [trans (fun x=>(R x)^2)]
    exact signed
  · rw [trans W]
    exact Wmean.trans (mul_le_mul_of_nonneg_right e2 Ap.le)

end Wave3GMainFloorResident

#print axioms Wave3GMainFloorResident.resident
