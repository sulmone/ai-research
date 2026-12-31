/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Wave3GMainFloorFrame
import all Wave3GTerminalTrial

@[expose] public section

noncomputable section
namespace Wave3GMainFloorExecuted

open Filter Finset Real IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingPublic
open FifthOwnRationalPopulation AuxiliaryPrintedScales OriginalFiniteCoefficientLaw
open TenScreenSchedule Wave3GMainWidenedRoom Wave3GMainFloorVariance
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

def once {N n q Q r : ℕ} (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) (B : ℚ)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (xs : List (Option ℤ)) (bad : ℤ) :
    Reader (FifthRecursiveSourceTransaction.Result N Unit) :=
  Wave3GTerminalTrial.trial rh (Link1AcceptedClosure.production_character_grh grh)
    q (height delta_10 N) (alphabet delta_10 (searchWidth (B:ℝ)) N) Q r
    (alphabet delta_10 1000 N) (LatePrivateCutoffs.units B N) s
    (MainParentChildIncidences.tapeForm Q r f xs) bad 0 (fun _=>.done .failed)

/-- There is no auxiliary or Main recursive call from this frame
after it verifies the report at the retimed base. -/
def run {N n q Q r : ℕ} (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH)
    (B : ℚ) (f : FieldIncidences.Form (n+2)) (s : ZMod q) (xs : List (Option ℤ)) (bad : ℤ) :
    Reader (Calls×Outcome N Word) :=
  let k := quota B N
  ReachedFloorCounterDraft.drive (once (N:=N) (Q:=Q) (r:=r) rh grh B f s xs bad) k k k

theorem success_eq {N n q Q r : ℕ} (rh : RiemannHypothesis)
    (grh : PaperTheorem.PrimitiveDirichletGRH) (B : ℚ)
    (f : FieldIncidences.Form (n+2)) (s : ZMod q) (xs : List (Option ℤ)) (bad : ℤ) :
    BitZFair.law.real (Wave3GTerminalTrial.success (N:=N) rh
      (Link1AcceptedClosure.production_character_grh grh)
      q (height delta_10 N) (alphabet delta_10 (searchWidth (B:ℝ)) N) Q r
      (alphabet delta_10 1000 N) (LatePrivateCutoffs.units B N) s
      (MainParentChildIncidences.tapeForm Q r f xs) bad 0 (fun _=>.done .failed)) =
    (once (N:=N) (Q:=Q) (r:=r) rh grh B f s xs bad).mean score := by
  unfold Wave3GTerminalTrial.success once
  rw [Wave3FReaderFair.fair_probability]
  apply congrArg _
  funext a
  cases h : a.outcome.failedFlag <;> simp [score,h]

private theorem reserve : ∀ᶠ N : ℕ in atTop,
    (3*(17+72*varianceFactor)+3)*(D N)^(-7*IntegerInputScales.B N) ≤
      (D N)^(-6*IntegerInputScales.B N) := by
  let C := 3*(17+72*varianceFactor)+3
  filter_upwards [Dtop.eventually_ge_atTop C,schedule 1] with N cD geo
  let b := IntegerInputScales.B N
  have d1 : 1≤D N := (by norm_num : (1:ℝ)≤8000000).trans geo.1
  have d0 : 0<D N := zero_lt_one.trans_le d1
  have b1 : 1≤b := geo.2.2.2.2.1
  have pay : C≤(D N)^b := cD.trans
    ((rpow_one (D N)).symm.le.trans (rpow_le_rpow_of_exponent_le d1 b1))
  calc
    _ ≤ (D N)^b*(D N)^(-7*b) := mul_le_mul_of_nonneg_right pay (rpow_nonneg d0.le _)
    _ = (D N)^(-6*b) := by rw [←rpow_add d0]; congr 1; ring

/-- The real rank, report, and capped retry reader pays the final active
Main debit on the same marked field, with the ordered child reader idle. -/
theorem debit (rh : RiemannHypothesis) (grh : PaperTheorem.PrimitiveDirichletGRH) {B : ℚ}
    (blo : A_10≤(B:ℝ)) (bhi : (B:ℝ)≤24/25) :
    ∀ᶠ N : ℕ in atTop,∀ {n q : ℕ} [Fact q.Prime],n+2=degree N → 2<q →
    LatePrivateCutoffs.units B N<q → log (q:ℝ)≤(97/100:ℝ)*H N →
    let M := height delta_10 N
    let y := alphabet delta_10 1000 N
    (∀ l : ℕ,l.Prime → l≤y → ¬l∣N) →
    ∀ {g : Polynomial (ZMod 2)},Irreducible g → g.Monic → g.natDegree=n+2 →
    ∀ (family : BaseFamily N n M g) (large : 64≤N.size) (env : 0<envSize M) (bad : ℤ),
    let f := fun Q r=>family.form Q r
    let A := law N B large env
    PhysicalRootedLaw.count A (PhysicalRootedLaw.mark (q:=q) f)
      (fun z=>(run (N:=N) (Q:=z.1.1.1) (r:=z.1.1.2) rh grh B
        (f z.1.1.1 z.1.1.2) z.2 z.1.2 bad).mean failure) ≤ (D N)^(-6*IntegerInputScales.B N) := by
  filter_upwards [Wave3GMainFloorResidentMass.mass rh grh blo bhi,
    Wave3GMainResidentRank.physical rh blo,Wave3GMainFloorFrame.retry_price blo 1,
    Wave3GMainFloorScreen.successFloor rh grh blo,Wave3GMainFloorParams.bounds blo bhi,
    Wave3GMainRetimedMarkMass.mark_mass,
    OriginalWeightedExcess.exponentialReserve 7 0 1 (by norm_num) (by norm_num) (by norm_num),
    reserve] with N resident rank retries reports params mass expPay small
  intro n q prime deg q2 qmin qlog M y rough g irr mon bd family large env bad f A
  let δ := delta_10
  let V := alphabet δ (searchWidth (B:ℝ)) N
  let dFloor := exp (-(((1/δ+δ*searchWidth (B:ℝ)+Wave3GMainTerminalRoom.mainNoiseRate)/(3*(B:ℝ))+1/1000)*H N))
  let θ := (childReference q y M V/4)*dFloor
  let Z := fun Q r s x=>∑v∈childBox q y M V Q r s,testValue B N n q Q r (f Q r) v x
  let scarce := fun z : PhysicalRootedLaw.Tape×ZMod q=>Z z.1.1.1 z.1.1.2 z.2
    (PhysicalFiniteSampler.decode (n+2) z.1.2)<θ
  let miss := fun z : PhysicalRootedLaw.Tape×ZMod q=>
    (run (N:=N) (Q:=z.1.1.1) (r:=z.1.1.2) rh grh B (f z.1.1.1 z.1.1.2) z.2 z.1.2 bad).mean failure
  let marks := PhysicalRootedLaw.mark (q:=q) f
  obtain ⟨qlo,qt,_,_,_⟩ := params q qmin qlog
  have comp (z : PhysicalRootedLaw.Tape) (hz : z∈A.support) (s : ZMod q) (hit : marks z s) :
      miss (z,s) ≤ (if scarce (z,s) then (1:ℝ) else 0)+exp (-(1*H N)) := by
    let Q := z.1.1
    let r := z.1.2
    let x := PhysicalFiniteSampler.decode (n+2) z.2
    let trial := once (N:=N) (Q:=Q) (r:=r) rh grh B (f Q r) s z.2 bad
    let p := trial.mean score
    have same : miss (z,s)=(1-p)^(quota B N) :=
      Wave3GMainFloorFrame.exhaustion trial _ _ _ le_rfl le_rfl
    have p0 : 0≤p := score_nonneg trial
    have p1 : p≤1 := by
      rw [←trial.mean_const (1:ℝ)]
      exact PrintedDovetailRound.mean_mono _ (fun z=>by unfold score; split <;> norm_num)
    rw [same]
    by_cases low : scarce (z,s)
    · rw [ite_eq_left low]
      exact (pow_le_one₀ (sub_nonneg.mpr p1) (sub_le_self _ p0)).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · rw [ite_eq_right low,zero_add]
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
        reaches.1 bad 0 (fun _=>.done .failed)
      rw [success_eq (N:=N) (Q:=Q) (r:=r) rh grh] at passed
      have pf : (1/48)*exp (-((loss (B:ℝ) 1000+2/1000)*H N))≤p := by
        have pay := mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ)≤15/16)
        refine le_trans ?_ (pay.trans passed)
        nlinarith only [exp_pos (-((loss (B:ℝ) 1000+2/1000)*H N))]
      exact retries p p1 pf
  have bound := Wave3GMainFloorRetry.countMono A marks miss
    (fun z=>(if scarce z then 1 else 0)+exp (-(1*H N))) comp
  rw [Wave3GMainFloorRetry.countAddConst] at bound
  have first := resident deg q2 qmin qlog rough irr mon bd family large env
  have total := mass B large env n q deg q2 qt f
  have e : exp (-(1*H N))≤(D N)^(-7*IntegerInputScales.B N) := by
    rw [show -7*IntegerInputScales.B N=-(7*IntegerInputScales.B N) by ring,
      show -(1*H N)=(-1)*H N by ring]
    simpa only [add_zero] using expPay
  have second : exp (-(1*H N))*PhysicalRootedLaw.count A marks (fun _=>1) ≤
      3*(D N)^(-7*IntegerInputScales.B N) := calc
    _ ≤ exp (-(1*H N))*3 := mul_le_mul_of_nonneg_left total (exp_pos _).le
    _ = 3*exp (-(1*H N)) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by norm_num)
  exact bound.trans ((add_le_add first second).trans (by rw [←add_mul]; exact small))

end Wave3GMainFloorExecuted

#print axioms Wave3GMainFloorExecuted.debit
