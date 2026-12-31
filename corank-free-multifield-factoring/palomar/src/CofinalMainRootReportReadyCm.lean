/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainRootFastConfidenceCm
public import MainTenSourceRationalShapeCm
public import Wave3GMainTerminalNorm
public import Batteries.Tactic.OpenPrivate
import all LateAuxiliaryPoolSupport

@[expose] public section

/-! The actual Main request supplies the report floors and the full
unmarked arguments on its measured field law. -/
noncomputable section
namespace CofinalMainRootReportReadyCm

open Filter Finset Real BitTape IntegerInputScales
open BitTape.Private.Entry (Setting)
open FifthIncoming (denominatorLe fieldPrimes offsets envSize sampledForm)
open FifthIncomingPublic (BaseFamily)
open FifthOwnRationalPopulation (physical rationalCutoff mainRanges timeTop)
open FifthHighBoxes (E)
open Wave3GPrivateTenMainInputs (degree fieldHeight law sigma sigma_pos base)
open Wave3GMainRoute10 (route10)
open MainRoutedSchedule (levelBits)
open TenScreenSchedule (delta_10)
open LatePrivateCutoffs (units units_limit)
open CofinalMainRootRequestGeometryCm (request tag rootWidth)
open CofinalMainChildDeletionMomentCm (childBad SampleAgreement)
open MainTenSourceGateCm (ordinary)
open MainTenSourceCleanCm (clean)
open CofinalActualMainRootDebitCm (Shape Counts)
open MainHybridFairReaderCm (root)
open MainHybridFrameDebitCm (failed)
open MainInternalDepthFirst (budgetScale)
open CantorPointCountFibres (LPPPointCountFibres)
open FastEllipticTargetOnly (TargetTriples)
open OriginalFiniteCoefficientLaw (vectors)
open private vectorSupport from LateAuxiliaryPoolSupport
open scoped Classical Polynomial Topology

set_option autoImplicit false
set_option maxRecDepth 37000
set_option maxHeartbeats 8500000

theorem floors {B : ℚ} (bp : (0:ℝ)<B) (hi : B≤24/25) (cutoff : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ} (a : Setting k N) (p : ℕ),
      let r := request B a p
      cutoff ≤ r.params.base ∧ r.params.base ≤ r.params.Y ∧ cutoff ≤ r.params.y := by
  have Bhi : (B:ℝ) ≤ 24/25 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hi
    rw [show (((24/25:ℚ)):ℝ) = 24/25 by norm_num] at h
    exact h
  have unitsPos (N : ℕ) : 0<units B N := Nat.pow_pos (by decide)
  have half : 0<(B:ℝ)/2 := half_pos bp
  let C := log ((cutoff+1:ℕ):ℝ)
  filter_upwards [BitYCutoff.lower unitsPos (units_limit bp) (half_lt_self bp),
    BitYCutoff.upper unitsPos (units_limit bp) (show (B:ℝ)<964/1000 from Bhi.trans_lt (by norm_num)),
    MainMarkedEarlyLevelCm.geometry hi,mainRanges,timeTop.eventually_ge_atTop (C/(B/2)),
    timeTop.eventually_ge_atTop C,timeTop.eventually_ge_atTop 0]
    with N lower upper geometry ranges enough ratEnough H0
  intro k a p r
  let j := route10 (tag N B p)
  let e' := levelBits N (j+1)
  have pre (i : Fin 10) : route10 i<6 := by fin_cases i <;> decide
  have baseEq : 2^base N B=units B N := by
    unfold base units
    rw [Nat.size_pow,Nat.add_sub_cancel]
  have baseCut : cutoff ≤ units B N := by
    have exponent : C≤((B:ℝ)/2)*H N := by
      simpa only [mul_comm] using (div_le_iff₀ half).mp enough
    have edge : ((cutoff+1:ℕ):ℝ) ≤ units B N :=
      (exp_log (by positivity : 0<((cutoff+1:ℕ):ℝ))).symm.le.trans
        ((exp_le_exp.mpr exponent).trans lower)
    exact (Nat.le_succ cutoff).trans (Nat.cast_le.mp edge)
  obtain ⟨_,eqNext,_,_,_,_,nextTime,_,_,_,_⟩ := geometry j (pre (tag N B p))
  change MainRetimedMarkedReserveCm.level N B (j+1)=e' at eqNext
  rw [eqNext] at nextTime
  have nextLog : E e'=log ((2^e':ℕ):ℝ) := by simp [E,log_pow]
  have baseFit : units B N≤2^e' := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact upper.trans ((exp_le_exp.mpr (show (964/1000:ℝ)*H N ≤ E e' by
      linarith only [nextTime,H0])).trans_eq (by rw [nextLog,exp_log (by positivity)]))
  have rationalPos : 0<(rationalCutoff N:ℝ) := by unfold rationalCutoff; positivity
  have rat : cutoff ≤ rationalCutoff N := by
    have edge : ((cutoff+1:ℕ):ℝ) ≤ rationalCutoff N := (log_le_log_iff (by positivity) rationalPos).mp
      (show C ≤ log (rationalCutoff N:ℝ) from
        (ratEnough.trans (by linarith only [H0] : H N≤1000*H N)).trans ranges.2.2.2.2.2.2.1)
    exact (Nat.le_succ cutoff).trans (Nat.cast_le.mp edge)
  change cutoff≤2^base N B ∧ 2^base N B≤2^e' ∧ cutoff ≤ rationalCutoff N
  rw [baseEq]
  exact ⟨baseCut,baseFit,rat⟩

theorem arguments {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ {k n : ℕ} (a : Setting k N) (p : ℕ),
      let r := request B a p
      ∀ s : ZMod r.s.q, Shape r s → units B N<p →
      p≤2^levelBits N (route10 (tag N B p)) → n+2=degree N →
      ∀ (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N))
        {g : Polynomial (ZMod 2)} (family : BaseFamily N n (fieldHeight N) g)
        (z : PhysicalRootedLaw.Tape),
      z∈(law N B large env).support → SampleAgreement a family.form z →
      ∀ v∈ordinary r,(r.task false v).a ≤ N^3 ∧ (r.task false v).b ≤ N^3 := by
  have bp : (0:ℝ)<B := (by norm_num : (0:ℝ)<9508/10000).trans_le low
  have dp : 0<delta_10 := by norm_num [delta_10]
  have du : delta_10<2 := by norm_num [delta_10]
  filter_upwards [MainTenSourceRationalShapeCm.geometry low high,
    Wave3GMainTerminalNorm.coefficients dp du (fun N=>sigma N B) (Wave3GMainTerminalNorm.main_radius_le bp),
    PhysicalAuxiliaryBaseCenter.scales delta_10 dp du] with N box coefficients degreeRoom
  intro k n a p r s shape above cap deg large env g family z support same v vOrd
  obtain ⟨eqN,eqQ,eqR,eqXS,eqF,_⟩ := same
  subst n
  have jp : 0<N.size := (by decide : 0<64).trans_le large
  let VLaw := vectors (sigma N B) N.size (sigma_pos B large) jp (degree N)
  change z∈(PhysicalUnmarkedLaw.rational (fieldHeight N) env).support.sigma (fun _ => VLaw.support) at support
  have supported : z.2∈VLaw.support := (mem_sigma.mp support).2
  have samples := vectorSupport (sigma_pos B large) jp (degree N) supported
  have hQ : a.s.Q∈fieldPrimes (fieldHeight N) := shape.field
  have hr : a.s.r∈offsets (fieldHeight N) := shape.address
  have sameF : a.s.f=family.form a.s.Q a.s.r := by rw [eqQ,eqR]; exact eqF
  have coef := coefficients deg family a.s.Q hQ a.s.r hr z.2 samples.2
  have field (i : Fin (r.d+1)) : (r.F i).natAbs ≤ N := by
    change (sampledForm a.s.Q a.s.r a.s.f a.s.xs i).natAbs ≤ N
    rw [sameF,eqXS]
    exact coef i
  have vRat := (mem_filter.mp vOrd).1
  obtain ⟨_,ab,_,_,den,_,_,_⟩ := physical shape.prime.pos hQ hr vRat
  have V0 : 0<rootWidth N B p := Nat.pow_pos (by decide)
  have W : rootWidth N B p ^ 2 ≤ fieldHeight N := (box (tag N B p) p shape.prime above cap).square
  have VLe : rootWidth N B p ≤ fieldHeight N := (Nat.le_mul_of_pos_right _ V0).trans
    (by simpa only [pow_two] using W)
  have bM := (denominatorLe den).trans VLe
  have aM := ab.le.trans bM
  have MLe := Wave3GTerminalNorm.heightLe delta_10 shape.positive
  have degreeLe : r.d+1 ≤ N := by
    change a.s.n+2+1 ≤ N
    rw [deg]
    exact Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n:=degree N)).trans_le (degreeRoom.1.trans MLe))
  have height : (fieldHeight N)^r.d ≤ N := by
    change (fieldHeight N)^(a.s.n+2) ≤ N
    rw [deg]
    exact Wave3GTerminalNorm.heightPow delta_10 N
  have off : a.s.r ≤ fieldHeight N := (mem_Ioc.mp hr).2.trans (by omega)
  have rat : (r.task false v).a ≤ N^3 := by
    change (a.s.r*v.2-a.s.Q*v.1)/p ≤ N^3
    calc
      _ ≤ a.s.r*v.2 := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      _ ≤ N*N := Nat.mul_le_mul (off.trans MLe) (bM.trans MLe)
      _ ≤ _ := by rw [pow_succ,pow_two]; exact Nat.le_mul_of_pos_right _ shape.positive
  refine ⟨rat,?_⟩
  have nn := MainInternalChildLoop.normHeight r.F v degreeLe height aM bM field
  change BitPrivateInternalInput.norm r.F v ≤ N ^ 3
  rw [BitPrivateInternalInput.norm_eq]
  exact nn

theorem reached (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {ε : ℝ} (ep : 0<ε) (models : TargetTriples ε) {B : ℚ} (low : (9508/10000:ℝ) ≤ B) (high : B≤24/25) :
    ∀ᶠ N : ℕ in atTop, ∀ {k n : ℕ} (a : Setting k N) (p : ℕ),
      let r := request B a p
      let reject := childBad B (tag N B p) a
      ∀ s : ZMod r.s.q, Shape r s → units B N<p →
      p≤2^levelBits N (route10 (tag N B p)) → n+2=degree N →
      ∀ (large : 64 ≤ N.size) (env : 0<envSize (fieldHeight N))
        {g : Polynomial (ZMod 2)} (family : BaseFamily N n (fieldHeight N) g)
        (z : PhysicalRootedLaw.Tape),
      z∈(law N B large env).support → SampleAgreement a family.form z →
      ∀ {μ rd ad : ℝ}, Counts r reject μ rd ad →
      (root (MainRetimedMarkedReserveCm.plan N B) a p).mean failed≤1/(budgetScale N:ℝ) := by
  have bp : (0:ℝ)<B := (by norm_num : (0:ℝ)<9508/10000).trans_le low
  obtain ⟨cutoff,paid⟩ := CofinalMainRootFastConfidenceCm.numerical rh grh lpp ep models
  filter_upwards [floors bp high cutoff,arguments low high] with N floor bounds
  intro k n a p r reject s shape above cap deg large env g family z seen same μ rd ad counts
  obtain ⟨baseMin,cut,rationalMin⟩ := floor a p
  exact paid B a p s shape baseMin cut rationalMin counts
    (fun v hv => bounds a p s shape above cap deg large env family z seen same v
      (MainTenSourceCleanCm.subset r reject hv))

end CofinalMainRootReportReadyCm

#print axioms CofinalMainRootReportReadyCm.floors
#print axioms CofinalMainRootReportReadyCm.arguments
#print axioms CofinalMainRootReportReadyCm.reached
