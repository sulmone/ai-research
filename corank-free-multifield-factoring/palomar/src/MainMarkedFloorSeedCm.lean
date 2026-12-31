/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MainMarkedFloorPowerCm
public import Wave3GMainFloorExecuted
public import Batteries.Tactic.OpenPrivate
import all Wave3GMainFloorExecuted
import all Wave3GTerminalTrial

@[expose] public section

noncomputable section
namespace MainMarkedFloorSeedCm

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation AuxiliaryPrintedScales OriginalFiniteCoefficientLaw
open TenScreenSchedule Wave3GMainWidenedRoom
open Wave3GMainFloorVariance (varianceFactor)
open Wave3GPrivateTenMainInputs (law sigma sigma_pos degree base width)
open Wave3GMainFloorSquare (testValue)
open FiniteExpectation OriginalFieldLaw FifthChildRationalPopulation
open MainInternalRequestLoop (Word)
open MainInternalChildLoop (Outcome)
open AuxiliaryExecutedCounters (Calls)
open FairStoppedSuffix FairStoppedSuffix.Reader
open Wave3GMainFloorFrame (quota failure)
open Wave3GTerminalScreen (score)
open scoped Classical Topology
open private score_nonneg from Wave3GTerminalTrial

set_option maxRecDepth 18000
set_option maxHeartbeats 13000000

open Wave3GMainFloorExecuted (run once success_eq)
open private reserve from Wave3GMainFloorExecuted
open MainInternalDepthFirst (budgetScale)

theorem reached (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : A_10≤(B:ℝ)) (bhi : (B:ℝ)≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime],n+2=degree N → 2<q →
    LatePrivateCutoffs.units B N<q → log (q:ℝ)≤(97/100:ℝ)*H N →
    let M := height delta_10 N
    let y := alphabet delta_10 1000 N
    (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
    ∀ {g : Polynomial (ZMod 2)},Irreducible g → g.Monic → g.natDegree=n+2 →
    ∀ (family : BaseFamily N n M g) (large : 64≤N.size) (env : 0<envSize M) (bad : PhysicalRootedLaw.Tape→ℤ),
    let f := fun Q r=>family.form Q r
    let A := law N B large env
    PhysicalRootedLaw.count A (PhysicalRootedLaw.mark (q:=q) f)
      (fun z=>if 1/(budgetScale N:ℝ) < (run (N:=N) (Q:=z.1.1.1) (r:=z.1.1.2) rh grh B
        (f z.1.1.1 z.1.1.2) z.2 z.1.2 (bad z.1)).mean failure then 1 else 0) ≤ (D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [Wave3GMainFloorResidentMass.mass rh grh blo bhi,
    Wave3GMainResidentRank.physical rh blo,Wave3GMainFloorFrame.retry_bound blo,
    Wave3GMainFloorScreen.successFloor rh grh blo,Wave3GMainFloorParams.bounds blo bhi,
    MainMarkedFloorPowerCm.threshold,IntegerInputScales.geometry,reserve]
    with N resident rank retries reports params pays geo small
  intro n q prime deg q2 qmin qlog M y rough g irr mon bd family large env bad f A
  let δ := delta_10
  let V := alphabet δ (searchWidth (B:ℝ)) N
  let dFloor := exp (-(((1/δ+δ*searchWidth (B:ℝ)+Wave3GMainTerminalRoom.mainNoiseRate)/(3*(B:ℝ))+1/1000)*H N))
  let θ := (childReference q y M V/4)*dFloor
  let Z := fun Q r s x=>∑v∈childBox q y M V Q r s,testValue B N n q Q r (f Q r) v x
  let scarce := fun z : PhysicalRootedLaw.Tape×ZMod q=>Z z.1.1.1 z.1.1.2 z.2
    (PhysicalFiniteSampler.decode (n+2) z.1.2)<θ
  let miss := fun z : PhysicalRootedLaw.Tape×ZMod q=>
    (run (N:=N) (Q:=z.1.1.1) (r:=z.1.1.2) rh grh B (f z.1.1.1 z.1.1.2) z.2 z.1.2 (bad z.1)).mean failure
  let marks := PhysicalRootedLaw.mark (q:=q) f
  obtain ⟨qlo,qt,_,_,_⟩ := params q qmin qlog
  have comp (z : PhysicalRootedLaw.Tape) (hz : z∈A.support) (s : ZMod q) (hit : marks z s) :
      (if 1/(budgetScale N:ℝ) < miss (z,s) then (1:ℝ) else 0) ≤ (if scarce (z,s) then 1 else 0) := by
    let Q := z.1.1
    let r := z.1.2
    let x := PhysicalFiniteSampler.decode (n+2) z.2
    let trial := once (N:=N) (Q:=Q) (r:=r) rh grh B (f Q r) s z.2 (bad z)
    let p := trial.mean score
    have same : miss (z,s)=(1-p)^(quota B N) :=
      Wave3GMainFloorFrame.exhaustion trial _ _ _ le_rfl le_rfl
    have p0 : 0≤p := score_nonneg trial
    have p1 : p≤1 := by
      rw [←trial.mean_const (1:ℝ)]
      exact PrintedDovetailRound.mean_mono _ (fun z=>by unfold score; split <;> norm_num)
    by_cases low : scarce (z,s)
    · rw [ite_eq_left low]
      split <;> norm_num
    · rw [ite_eq_right low]
      have affordable : miss (z,s)≤1/(budgetScale N:ℝ) := by
        have hA : z.1∈(fieldPrimes M)×ˢ(offsets M) := (mem_sigma.mp hz).1
        obtain ⟨hQ,hr⟩ := mem_product.mp hA
        have hzWord := (mem_sigma.mp hz).2
        have len : z.2.length=n+2 := by
          have a := (LateMainSourceWordSupport.word (sigma_pos B large)
            ((by decide : 0 < 64).trans_le large) (degree N) hzWord).1
          exact a.trans deg.symm
        let E := FifthChildRootLaw.event (Q:=Q) (r:=r) (f Q r) s
        have reaches := (FifthIncomingDebit.markSupport (f Q r) s hit.1 len).mp hit
        have root : x∈E := reaches.2
        have supported : z.2∈(Wave3GMainTerminalTape.tape B N large E).support := by
          have word : z.2∈(vectors (sigma N B) N.size (sigma_pos B large)
              ((by decide : 0<64).trans_le large) (n+2)).support := by
            rw [deg]
            exact hzWord
          unfold Wave3GMainTerminalTape.tape
          unfold conditioned
          split
          · exact mem_filter.mpr ⟨word,reaches⟩
          · exact word
        have qlo' : alphabet delta_10 (94/100) N≤q := by
          convert qlo using 2
          norm_num
        have floor := rank (cut:=2^base N B) qlo' qlog hQ hr s hit.1 (f Q r) x root
          (le_of_not_gt low)
        have passed := reports deg family Q hQ r hr s hit.1 large z.2 supported x root
          reaches.1 (bad z) 0 (fun _=>.done .failed)
        rw [success_eq (N:=N) (Q:=Q) (r:=r) rh grh] at passed
        have pf : (1/48)*exp (-((loss (B:ℝ) 1000+2/1000)*H N))≤p := by
          have pay := mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ)≤15/16)
          refine le_trans ?_ (pay.trans passed)
          nlinarith only [exp_pos (-((loss (B:ℝ) 1000+2/1000)*H N))]
        rw [same]
        exact (retries p p1 pf).trans pays
      rw [ite_eq_right (not_lt.mpr affordable)]
  have bound := Wave3GMainFloorRetry.countMono A marks
    (fun z=>if 1/(budgetScale N:ℝ) < miss z then 1 else 0)
    (fun z=>if scarce z then 1 else 0) comp
  have first := resident deg q2 qmin qlog rough irr mon bd family large env
  refine bound.trans (first.trans ?_)
  have reserve :
      3*(17+72*varianceFactor)≤3*(17+72*varianceFactor)+3 := by linarith
  exact (mul_le_mul_of_nonneg_right reserve (rpow_nonneg (zero_le_one.trans geo.1) _)).trans small


end MainMarkedFloorSeedCm

#print axioms MainMarkedFloorSeedCm.reached
