/- SPDX-License-Identifier: MIT -/
/- Portions adapted from the Brown formalization, Copyright (c) 2026 Adam Brown. -/
module

public import MainTenSourceRationalLawCm
public import MainTenSourcePairTestCm
public import MainTenSourceProxyCm
public import MainTenSourceRefEnvelopeCm
public import MainTenSourceAnchorReferenceCm
public import Wave3GMainRetimedSmoothTail
public import Batteries.Tactic.OpenPrivate
import all MainRoutedOwnTail

@[expose] public section

/-! Concentration of the ordinary source count on the retimed unmarked
address and its original coefficient tape, with exhaustion included. -/
noncomputable section
namespace MainTenSourceCountTailCm

open Filter Real Finset IntegerInputScales FifthIncoming FifthIncomingPublic
open FifthOwnFieldCount
open FifthOwnRationalPopulation (points reference bad mesh rationalCutoff rootScale workScale scaleTop timeTop)
open MainRoutedOwnTail (price ratio closeConstant)
open MainRoutedOwnPoint (rate)
open MainRoutedOwnCenter (cap)
open OriginalMainCalibration PhysicalPointTest OriginalMainLocalCount
open Wave3GPrivateTenMainInputs (sigma sigma_pos degree fieldHeight width)
open MainRetimedCutRecurrenceCm (base)
open MainRoutedSchedule (levelBits)
open Wave3GMainRoute10 (route10)
open Wave3GMainRetimedSite (radius)
open Wave3GMainRetimedFarPair (score)
open Wave3GMainRetimedIncidence (ordinaryPoints)
open Wave3GMainRetimedSmoothTail (centre count)
open MainUnmarkedCoefficientPairCm (anchorRef)
open private prices ratioPositive centeredSum weightedBadMean from MainRoutedOwnTail
open scoped Topology Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 12000000

private theorem diagonalBudget :
    ∀ᶠ N : ℕ in atTop,2*exp (2*H N-workScale N/4000000) ≤ price N := by
  filter_upwards [scaleTop.eventually_ge_atTop 16000000,timeTop.eventually_ge_atTop 1,
    OriginalWeightedExcess.exponentialReserve 8 0 2 (by norm_num) (by norm_num) (by norm_num),
    IntegerInputScales.schedule 2,IntegerInputScales.geometry] with N scale time reserve sched geo
  have H0 : 0 ≤ H N := by linarith only [time]
  have s : 16000000*H N ≤ workScale N := mul_le_mul_of_nonneg_right scale H0
  have red : 2*H N-workScale N/4000000 ≤ -2*H N := by linarith only [s]
  have raw : exp (-2*H N) ≤ (D N)^(-8*IntegerInputScales.B N) := by
    simpa only [add_zero, neg_mul] using reserve
  have b1 : 1 ≤ IntegerInputScales.B N := sched.2.2.2.2.1
  have D2 : (2:ℝ) ≤ D N := (by norm_num : (2:ℝ) ≤ 8000000).trans sched.1
  have Db := D2.trans ((rpow_one (D N)).symm.le.trans (rpow_le_rpow_of_exponent_le geo.1 b1))
  calc
    _ ≤ 2*(D N)^(-8*IntegerInputScales.B N) := mul_le_mul_of_nonneg_left
      ((exp_le_exp.mpr red).trans raw) (by norm_num)
    _ ≤ (D N)^(IntegerInputScales.B N)*(D N)^(-8*IntegerInputScales.B N) :=
      mul_le_mul_of_nonneg_right Db (rpow_nonneg (zero_le_one.trans geo.1) _)
    _ = price N := by rw [←rpow_add (zero_lt_one.trans_le geo.1),price]; congr 1; ring

theorem with_reference (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) {n P p Q r : ℕ},
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → base N B ≤ e → LatePrivateCutoffs.units B N < p → p ≤ 2^e →
      p ∈ sourcePrimes P → Q ∈ fieldPrimes M → r ∈ offsets M →
      ¬bad (mesh N) y M V p Q r →
      ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b),
      (∀ v ∈ points y M V p Q r,IsCoprime (FieldIncidences.evaluation (family.form Q r) v) (FifthSourceUnit.step Q r v)) →
      let f := family.form Q r
      let μ := centre N n y (2^e') M V p Q r B f
      let τ := reference y M V p * anchorRef B N n e e'
      0 < τ ∧ (7/(16*AuxiliaryOuterBand.factor 1):ℝ)*τ≤μ ∧
      0 < μ ∧ DyadicCoefficientDraw.tape (sigma N B) N.size (n+2) (fun xs =>
        if μ/2 < |((ordinaryPoints n y (2^e') M V p Q r f xs).card:ℝ)-μ| then 1 else 0) ≤
        (D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [MainTenSourceRationalLawCm.reached rh lo hi,MainTenSourcePairTestCm.pair rh grh lo hi,
    MainTenSourceProxyCm.point rh grh lo hi,MainTenSourceRefEnvelopeCm.compare rh grh lo hi,
    MainTenSourceAnchorReferenceCm.compare rh grh lo hi,MainUnmarkedCoefficientPairCm.anchor_floor rh lo hi,
    MainMarkedEarlyLevelCm.geometry hi,
    Wave3GMainRetimedSmoothTail.concentration,InputDegreeScale.sizeTop.eventually_ge_atTop 64,
    prices,diagonalBudget,IntegerInputScales.geometry,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp Dtop).eventually_ge_atTop 64]
    with N law pair proxy compare anchor anchorFloor levels tail big reserves diagonal geo small
  intro i n P p Q r j e e' M V y deg elo above pcap hp hQ hr good b family unit f μ τ
  let S := points y M V p Q r
  let h := fun v : ℕ×ℕ => (FifthSourceUnit.step Q r v).natAbs
  let X := fun v => radius B N n 1 (h v) v
  let o : Mode e e' 1 zero_lt_one := .ordinary
  let d := fun v => ref o.ask ⌊X v⌋₊ (h v)
  let F := fun v x => fieldValue n Q r f v x
  let Y := fun v x => (test o.ask).read (F v x)
  let R := fun v x => score N n e' (h v) (X v) o.ask (F v x)
  let U := fun v x => Y v x-R v x
  let badAt := fun v x => OriginalMainScalarTypical.bad N (h v) (X v) (F v x)
  let D₀ := ∑v∈S,d v
  let m := reference y M V p
  let c := (S.card:ℝ)
  let J := ShortDescent.angleBins N
  let C := cap N
  let K := MainRoutedOwnPair.exceptionCoefficient N
  let η := price N
  let E₀ := finiteMean (sigma N B) N.size (n+2)
  have pp := (sourcePrimeData hp).1
  have sp : 0 < sigma N B := sigma_pos B big
  have jp : 0 < N.size := (by decide : 0 < 64).trans_le big
  have Vp : 0 < V := Nat.pow_pos (by decide)
  have Jp : 0 < J := Nat.ceil_pos.mpr (exp_pos _)
  have Jpos : 0 < (J:ℝ) := Nat.cast_pos.mpr Jp
  have data := law i p pp above pcap
  obtain ⟨pop,_,cells⟩ := data.box Q hQ r hr good
  change m/2 ≤ c at pop
  have mL : exp (workScale N/4000000) ≤ m := data.referenceLarge
  have cp : 0 < c :=
    (div_pos (exp_pos _) (by norm_num : (0:ℝ)<2)).trans_le ((div_le_div_of_nonneg_right mL (by norm_num)).trans pop)
  have Sn : S.Nonempty := card_pos.mp (Nat.cast_pos.mp cp)
  have dd (v) (hv : v∈S) : exp (-H N) ≤ d v := (compare i deg elo above pcap pp hQ hr v v hv hv).1
  have dpos (v) (hv : v∈S) : 0 < d v := (exp_pos _).trans_le (dd v hv)
  have Dp : 0 < D₀ := sum_pos dpos Sn
  have C0 : 0 ≤ C := rpow_nonneg (zero_le_one.trans geo.1) _
  have K0 : 0 ≤ K := by
    let u := (2*(N.size:ℝ)+3)*(5*(D N)^(300000:ℝ)+1)+1
    change (0:ℝ) ≤ 8*(u^2+2)+1
    linarith only [sq_nonneg u]
  have η0 : 0 ≤ η := rpow_nonneg (zero_le_one.trans geo.1) _
  have estimates (v) (hv : v∈S) := proxy i deg elo above pcap pp hQ hr family v hv
  have ccap (v) (hv : v∈S) : d v ≤ ratio*D₀/c := by
    apply (le_div_iff₀ cp).mpr
    have compat (w) (hw : w∈S) : d v ≤ ratio*d w := (compare i deg elo above pcap pp hQ hr v w hv hw).2
    have h := sum_le_sum (s:=S) compat
    simp only [sum_const,nsmul_eq_mul,←mul_sum] at h
    change c*d v ≤ ratio*D₀ at h
    rw [mul_comm (d v) c]
    exact h
  have sameMesh : mesh N = J := rfl
  rw [sameMesh] at cells
  have close := @FifthOwnThinGrid.onGood N y M V p Q r pp.pos hQ hr Vp Jp m cells
  change ((closePairs N S).card:ℝ) ≤ 13*(262145:ℝ)^2*m^2/(J:ℝ) at close
  have closeCard : ((closePairs N S).card:ℝ) ≤ closeConstant*c^2/(J:ℝ) := by
    apply close.trans
    have mp : 0 ≤ m := (exp_pos _).le.trans mL
    have bound := pow_le_pow_left₀ mp (show m ≤ 2*c by linarith only [pop]) 2
    have out := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound
      (by norm_num : (0:ℝ) ≤ 13*(262145:ℝ)^2)) Jpos.le
    exact out.trans_eq (congrArg (fun x : ℝ => x/(J:ℝ)) (by unfold closeConstant; ring))
  have cls : (∑z∈closePairs N S,d z.1*d z.2) ≤ closeConstant*ratio^2/(J:ℝ)*D₀^2 := by
    have pt z (hz : z∈closePairs N S) : d z.1*d z.2 ≤ (ratio*D₀/c)^2 := by
      have ⟨hv,hw⟩ := mem_product.mp (mem_filter.mp hz).1
      have k := mul_le_mul (ccap _ hv) (ccap _ hw) (dpos _ hw).le
        (div_nonneg (mul_nonneg ratioPositive.le Dp.le) cp.le)
      exact k.trans_eq (pow_two _).symm
    have s := sum_le_sum (s:=closePairs N S) pt
    simp only [sum_const,nsmul_eq_mul] at s
    exact s.trans ((mul_le_mul_of_nonneg_right closeCard (sq_nonneg _)).trans_eq
      (by field_simp [cp.ne',Jpos.ne'] <;> ring))
  have diag : c ≤ η*D₀^2 := by
    let l := exp (-H N)
    have lower : c*l ≤ D₀ := by
      have z := sum_le_sum (s:=S) dd
      simpa only [sum_const,nsmul_eq_mul] using z
    have cInv : 1 ≤ 2*exp (-(workScale N/4000000))*c := by
      have k := mul_le_mul_of_nonneg_left (show exp (workScale N/4000000) ≤ 2*c by
        linarith only [mL,pop]) (exp_pos (-(workScale N/4000000))).le
      rw [←exp_add,show -(workScale N/4000000)+workScale N/4000000=0 by ring,exp_zero] at k
      simpa only [mul_assoc,mul_left_comm,mul_comm] using k
    have id : (2*exp (2*H N-workScale N/4000000))*(c*l)^2 =
        (2*exp (-(workScale N/4000000))*c)*c := by
      dsimp only [l]
      rw [mul_pow,pow_two (exp _)]
      have shift : exp (2*H N-workScale N/4000000)*(exp (-H N)*exp (-H N)) =
          exp (-(workScale N/4000000)) := by rw [←exp_add,←exp_add]; congr 1; ring
      calc
        _ = 2*c^2*(exp (2*H N-workScale N/4000000)*(exp (-H N)*exp (-H N))) := by ring
        _ = _ := by rw [shift]; ring
    calc
      _ ≤ (2*exp (2*H N-workScale N/4000000))*(c*l)^2 := by
        rw [id]; simpa only [one_mul] using mul_le_mul_of_nonneg_right cInv cp.le
      _ ≤ η*D₀^2 := mul_le_mul diagonal
        (pow_le_pow_left₀ (mul_nonneg cp.le (exp_pos _).le) lower 2) (sq_nonneg _) η0
  have near (v) (hv : v∈S) (w) (hw : w∈S) (sep : v≠w) :
      E₀ (fun x => Y v x*Y w x) ≤ K*(d v*d w) := by
    rw [←mul_assoc]
    exact (le_abs_self _).trans (pair i deg elo above pcap hp hQ hr family v w hv hw sep (unit v hv) (unit w hw)).1
  have far (v) (hv : v∈S) (w) (hw : w∈S) (sep : v≠w)
      (gap : 1/(J:ℝ) ≤ |(w.1:ℝ)/w.2-(v.1:ℝ)/v.2|) :
      E₀ (fun x => R v x*R w x) ≤ η*(d v*d w) := by
    rw [mul_comm η]
    exact (le_abs_self _).trans ((pair i deg elo above pcap hp hQ hr family v w hv hw sep (unit v hv) (unit w hw)).2 gap)
  have y0 v x : 0 ≤ Y v x := (PhysicalSignedPhase.Test.unit (.ordinary (y:=2^e')) _).1
  have sqr := MainRoutedOwnTailCore.diagonalAndPairs S Y R U d (closeConstant*ratio^2/(J:ℝ)) K C η J
    sp jp K0 C0 η0 (fun v hv => (dpos v hv).le)
    (fun v x => by dsimp only [U]; ring) (fun v hv x => by
      obtain ⟨one,lower,upper,_⟩ := (estimates v hv).2.1 x
      exact ⟨one,y0 v x,lower,upper⟩) near far cls
  have MS : E₀ (fun x => (∑v∈S,R v x)^2) ≤ 3*η*D₀^2 := by
    apply sqr.trans
    have closePrice : (K+C^2)*(closeConstant*ratio^2/(J:ℝ)) ≤ η := by
      rw [←mul_div_assoc,←mul_assoc]
      exact reserves.1
    have moment := mul_le_mul_of_nonneg_right closePrice (sq_nonneg D₀)
    linarith only [diag,moment]
  let W := fun x => (C+1)*∑v∈S,d v*(if badAt v x then (1:ℝ) else 0)
  have ε : (D N)^(-(1/4:ℝ)) ≤ 1/64 := by
    rw [rpow_neg (zero_le_one.trans geo.1),←one_div]
    exact one_div_le_one_div_of_le (by norm_num) small
  have W0 x : 0 ≤ W x := mul_nonneg (by linarith only [C0]) (sum_nonneg fun v hv =>
    mul_nonneg (dpos v hv).le (by split <;> norm_num))
  have centered x : |(∑v∈S,U v x)-D₀| ≤ D₀/64+W x := by
    apply centeredSum S (fun v => U v x) d (fun v => badAt v x) C C0 (fun v hv => (dpos v hv).le)
    intro v hv
    obtain ⟨_,u0,u1,typ⟩ := (estimates v hv).2.1 x
    refine ⟨u0,u1,fun good => (typ good).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right ε (dpos v hv).le).trans_eq (by ring)
  have except : E₀ W ≤ η*D₀ := by
    have first := weightedBadMean sp jp S d badAt C (rate N) (by linarith only [C0])
      (fun v hv => (dpos v hv).le) (fun v hv => (estimates v hv).2.2)
    exact first.trans (mul_le_mul_of_nonneg_right reserves.2.2.1 Dp.le)
  have decomp x : count n y (2^e') M V p Q r f x = (∑v∈S,U v x)+(∑v∈S,R v x) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    have equal : ScalarPopulations.ordinary (2^e') (F v x) = Y v x := rfl
    rw [equal]
    dsimp only [U]
    ring
  obtain ⟨lower,_,prob⟩ := tail B n y (2^e') M V p Q r deg big f D₀ η Dp
    (fun x => ∑v∈S,U v x) (fun x => ∑v∈S,R v x) W decomp W0 centered MS except
    reserves.2.2.2.1 reserves.2.2.2.2.1 reserves.2.2.2.2.2.1
  let a := anchorRef B N n e e'
  let K₀ := AuxiliaryOuterBand.factor 1
  have j6 : j<6 := by fin_cases i <;> decide
  obtain ⟨eq,eqNext,_,_,_,_,_,_,_,_,_⟩ := levels j j6
  have eqLevel : MainRetimedMarkedReserveCm.level N B j=e := eq
  have eqNextLevel : MainRetimedMarkedReserveCm.level N B (j+1)=e' := eqNext
  have M0 : 0<M := (fieldPrimeData hQ).1.pos.trans_le (fieldPrimeData hQ).2.2
  have positiveAnchor := anchorFloor j j6 deg (eqLevel.symm ▸ elo) above (eqLevel.symm ▸ pcap) M0
  rw [eqLevel,eqNextLevel] at positiveAnchor
  have ap : 0<a := (exp_pos _).trans_le positiveAnchor
  have Kp : 0<K₀ := (exp_pos _).trans_le (le_max_left _ _)
  have point (v : ℕ×ℕ) (hv : v∈S) : a ≤ K₀*d v :=
    anchor i deg elo above pcap pp hQ hr v hv
  have sumAnchor : c*a ≤ K₀*D₀ := by
    have total := sum_le_sum (s:=S) point
    simpa only [c,D₀,sum_const,nsmul_eq_mul,←mul_sum] using total
  have halfAnchor : (m*a)/2 ≤ c*a := by
    calc
      _ = m/2*a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right pop ap.le
  have half : (m*a/2)/K₀ ≤ D₀ := (div_le_iff₀ Kp).mpr (halfAnchor.trans (by rw [mul_comm D₀ K₀]; exact sumAnchor))
  have centreAnchor : (7/(16*K₀):ℝ)*(m*a)≤μ := by
    calc
      _ = (7/8:ℝ)*((m*a/2)/K₀) := by ring
      _ ≤ (7/8:ℝ)*D₀ := mul_le_mul_of_nonneg_left half (by norm_num)
      _ ≤ μ := lower
  exact ⟨mul_pos ((exp_pos _).trans_le mL) ap,centreAnchor,
    (mul_pos (by norm_num) Dp).trans_le lower,prob.trans reserves.2.2.2.2.2.2⟩

theorem onGood (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    {B : ℚ} (lo : (9508/10000:ℝ) ≤ B) (hi : B ≤ 24/25) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 10) {n P p Q r : ℕ},
      let j := route10 i
      let e := levelBits N j
      let e' := levelBits N (j+1)
      let M := fieldHeight N
      let V := width N B e
      let y := rationalCutoff N
      n+2=degree N → base N B ≤ e → LatePrivateCutoffs.units B N < p → p ≤ 2^e →
      p ∈ sourcePrimes P → Q ∈ fieldPrimes M → r ∈ offsets M →
      ¬bad (mesh N) y M V p Q r →
      ∀ {b : Polynomial (ZMod 2)} (family : BaseFamily N n M b),
      (∀ v ∈ points y M V p Q r,IsCoprime (FieldIncidences.evaluation (family.form Q r) v) (FifthSourceUnit.step Q r v)) →
      let f := family.form Q r
      let μ := centre N n y (2^e') M V p Q r B f
      0 < μ ∧ DyadicCoefficientDraw.tape (sigma N B) N.size (n+2) (fun xs =>
        if μ/2 < |((ordinaryPoints n y (2^e') M V p Q r f xs).card:ℝ)-μ| then 1 else 0) ≤
        (D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [with_reference rh grh lo hi] with N ready
  intro i n P p Q r j e e' M V y deg fits above cap prime hQ hr good b family unit f μ
  exact (ready i deg fits above cap prime hQ hr good family unit).2.2

end MainTenSourceCountTailCm

#print axioms MainTenSourceCountTailCm.onGood
#print axioms MainTenSourceCountTailCm.with_reference
