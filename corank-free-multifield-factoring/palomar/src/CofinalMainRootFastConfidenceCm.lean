/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CofinalMainChildDeletionMomentCm
public import MainHybridNativeAlgebraicCm
public import LateInternalExecutedAlgebraic
public import Batteries.Tactic.OpenPrivate
import all MainHybridNativeAlgebraicCm
import all LateInternalExecutedAlgebraic

@[expose] public section

/-! The root admits the full unmarked norm to the actual fast report.
Its clean set supplies the numeric target condition of that report. -/
noncomputable section
namespace CofinalMainRootFastConfidenceCm

open Filter Finset BitTape
open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open FifthPrintedGateWiring (misses incompleteTrees missesFromTrees)
open CantorPointCountFibres (LPPPointCountFibres publishedFibres)
open FastEllipticTargetOnly (TargetTriples)
open MainHybridTrialLawCm (RatTape AlgTape LowTape HighTape algebraicBook)
open MainTenSourceCleanCm (clean)
open CofinalMainRootRequestGeometryCm (request tag rootSlope)
open CofinalMainChildDeletionMomentCm (childBad child_paid)
open CofinalActualMainRootDebitCm (Counts Shape)
open MainHybridFairReaderCm (root)
open MainHybridFrameDebitCm (failed)
open MainInternalDepthFirst (budgetScale)
open FieldIncidences (Point)
open private misses_right from MainHybridNativeAlgebraicCm
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 36500
set_option maxHeartbeats 8900000

private theorem fast {N : ℕ} (r : Request N) (K : Finset Point) (live : r.params.live=true)
    (mode : r.params.fast=true)
    (smooth : ∀ v∈K, SmoothIntervals.smooth r.params.Y (r.task false v).b)
    (fit : ∀ v∈K, (r.task false v).b ≤ N^3)
    (paid : ∀ v (mem : v∈K), ∀ h : 0<(r.task false v).b,
      16*(incompleteTrees N r.params.Y (FastEllipticTreeGate.report NativeLiteralPrimeTest.test (N^3) N.size
        r.params.base r.params.Y N.size (r.task false v).b h (fit v mem))).card ≤ Fintype.card (HighTape r)) :
    ∀ v∈K, 16*(misses N r.params.Y (r.task false v).b (algebraicBook (r.task false v))).card ≤
      Fintype.card (AlgTape r) := by
  intro v hv
  let x := (r.task false v).b
  have sm := smooth v hv
  have pos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers sm)
  let report := FastEllipticTreeGate.report NativeLiteralPrimeTest.test (N^3) N.size
    r.params.base r.params.Y N.size x pos (fit v hv)
  have eq : algebraicBook (r.task false v) = fun t : AlgTape r => (report t.2).report r.params.Y := by
    funext bits
    change (if r.params.live then if r.params.fast then _ else _ else _) = _
    rw [ite_eq_left live,ite_eq_left mode]
    change (if h : 0<x ∧ x ≤ N^3 then _ else _) = _
    rw [dite_eq_left ⟨pos,fit v hv⟩]
    rfl
  rw [eq]
  change 16*(misses N r.params.Y x (fun t : LowTape r × HighTape r =>
    (report t.2).report r.params.Y)).card ≤ Fintype.card (LowTape r × HighTape r)
  rw [misses_right (report:=fun t : HighTape r => (report t).report r.params.Y),Fintype.card_prod,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (missesFromTrees N r.params.Y report sm)).trans (paid v hv pos))

theorem numerical (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (lpp : LPPPointCountFibres)
    {ε : ℝ} (ep : 0<ε) (models : TargetTriples ε) :
    ∃ cutoff : ℕ, ∀ {N k : ℕ} (B : ℚ) (a : Setting k N) (p : ℕ),
      let r := request B a p
      let reject := childBad B (tag N B p) a
      ∀ (s : ZMod r.s.q), Shape r s → cutoff ≤ r.params.base →
      r.params.base ≤ r.params.Y → cutoff ≤ r.params.y →
      ∀ {μ rd ad : ℝ}, Counts r reject μ rd ad →
      (∀ v∈clean r reject,(r.task false v).a ≤ N^3 ∧ (r.task false v).b ≤ N^3) →
      (root (MainRetimedMarkedReserveCm.plan N B) a p).mean failed ≤ 1/(budgetScale N:ℝ) := by
  obtain ⟨bMin,yMin,high⟩ := FastEllipticTargetTree.gateSixteenth rh (publishedFibres lpp) ep models
  obtain ⟨rMin,rational⟩ := eventually_atTop.mp (MainExecutedRationalGate.allReports rh (publishedFibres lpp))
  refine ⟨max bMin (max yMin rMin),?_⟩
  intro N k B a p r reject s shape baseMin cut baseR μ rd ad counts arguments
  let K := clean r reject
  have rAtR : rMin ≤ r.params.y := (le_max_right _ _).trans ((le_max_right _ _).trans baseR)
  have rat : ∀ x,0<x → x ≤ N^3 →
      16*(incompleteTrees N r.params.y (MainExecutedRationalGate.report N r.params.y x)).card ≤ Fintype.card (RatTape r) :=
    fun x hx cap => rational r.params.y rAtR N x shape.positive hx cap
  have sm (v : Point) (hv : v∈K) : SmoothIntervals.smooth r.params.Y (r.task false v).b := by
    have h := (mem_filter.mp (MainTenSourceCleanCm.subset r reject hv)).2
    simpa [Request.task,BitPrivateInternalInput.norm_eq] using h
  have marked (v : Point) (hv : v∈K) (q : ℕ) (prime : q.Prime)
      (above : r.params.base<q) (dvd : q∣(r.task false v).b) (below : q ≤ r.params.Y) :
      ¬NumericalPrimeBands.bad q := by
    have member : q∈MainHybridMarkedCleanCm.keys r := mem_filter.mpr ⟨mem_Ioc.mpr ⟨above,below⟩,prime⟩
    have dvd' : q∣FieldIncidences.norm r.F v := by
      simpa [Request.task,BitPrivateInternalInput.norm_eq] using dvd
    have good := (mem_filter.mp hv).2 q member dvd'
    exact fun bad => good (Or.inr bad)
  have alg := fast r K rfl rfl sm (fun v hv => (arguments v hv).2) (fun v hv hx =>
    high N (N^3) N.size r.params.base r.params.Y (r.task false v).b hx (arguments v hv).2
      ((le_max_left _ _).trans baseMin) (((le_max_left _ _).trans ((le_max_right _ _).trans baseMin)).trans cut)
      cut (Nat.size_pos.mpr shape.positive) (MainExecutedAlgebraicGate.bitFit (arguments v hv).2)
      (marked v hv) NativeLiteralPrimeTest.test
      (fun q => Bool.eq_iff_iff.mpr ((NativeLiteralPrimeTest.correct rh grh q).trans decide_eq_true_iff.symm)))
  exact CofinalActualMainRootDebitCm.reached B a p s shape reject counts arguments rat alg
    (fun q _ _ slope _ good => child_paid B a p q slope good)

end CofinalMainRootFastConfidenceCm

#print axioms CofinalMainRootFastConfidenceCm.numerical
