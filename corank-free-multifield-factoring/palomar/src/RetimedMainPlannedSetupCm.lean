module

public import MainCofinalTailNoiseMountCm
public import RetimedMainExactSetupCm
public import Batteries.Tactic.OpenPrivate
public import PlannedCompactSetupCm
import all PlannedCompactSetupCm
public import FreshSetupEntryCm
import all FreshSetupEntryCm

public section

/-! Run the cofinal Main setup on the ordinary plan tapes. The saved
plan provides the Main frame exponents before the first coefficient draw. -/
noncomputable section
namespace RetimedMainPlannedSetupCm

open BitTape BitXCode
open BitTape.Compact (bin)
open BitTape.TreeIO (state tape)
open FreshSetupEntryCm (bank blank)
open FreshSetupBootCm (configured)
open PlannedCompactSetupCm (Tape index begin store)
open ProbePlanNumbersCm (Query)
open BitYBaseCalls (Coefficients initBody)
open private entry probes setup from PlannedCompactSetupCm
open private setupLink from FreshSetupEntryCm

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 3900000

def block :=
  ((((entry.subcall EnumeratedFreshNumericCm.block).seq (probes.subcall ProbeSourceMountCm.block)).seq
    (setup.subcall AfterNumericSetupCm.block)).seq MainCofinalTailNoiseMountCm.block).draw.seq
    (setup.drawSub (setupLink.drawSub FreshSetupPhaseCm.block))

set_option linter.constructorNameAsVariable false in
theorem exec_with (q : Query) (padding : ℕ) (B : ℚ)
    (a b : ℕ) (positive : 0<b) (floor : B=ScheduledThresholdCm.coefficient a b) (rest : T)
    (rates : q.tail.right.left=.pair (num a) (.pair (num b) rest))
    (observe : Store FreshSetupPhaseCm.Tape Cell → List Bool → Prop)
    (resume : ∀ built, Coefficients q.N (ProbePlanNumbersCm.degree q) built →
      ∃ final coins ticks,
        FreshSetupPhaseCm.block.Exec
          (RetimedMainExactSetupCm.readyBank q.N (ProbePlanNumbersCm.degree q)
            (Stage3NumericMountCm.height (ProbePlanNumbersCm.geometry q))
            (Stage3NumericMountCm.fields (ProbePlanNumbersCm.geometry q))
            (ProbePlanNumbersCm.probeWidth q) (FixedCompactProbeBudgetCm.fuel q.N) B built)
          final coins ticks ∧ observe final coins) :
    ∃ (outcome : Store PlannedCompactSetupCm.Core Cell) (phase : Store FreshSetupPhaseCm.Tape Cell)
      (coins : List Bool) (work : ℕ),
      block.Exec (begin q padding) (store outcome (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q)) coins work ∧
      (∀ i, outcome (.inl (.inr i)) = phase i) ∧ observe phase coins := by
  let k := index q padding
  let j := BitTapeClockCm.packedIndex k q.N
  let cutoff := BitYCutoffCm.f k q.N
  let A := ProbePlanNumbersCm.probeWidth q
  let fuel := FixedCompactProbeBudgetCm.fuel q.N
  let n := ProbePlanNumbersCm.degree q
  let h := Stage3NumericMountCm.height (ProbePlanNumbersCm.geometry q)
  let fields := Stage3NumericMountCm.fields (ProbePlanNumbersCm.geometry q)
  let prep := ProbeBookEntryCm.inputPrefix q.N n A
  let publicState := configured q.N j cutoff (Stage3NumericMountCm.plan (ProbePlanNumbersCm.geometry q))
  let saved := ProbeSourceMountCm.saved q
  let emptyTape : Store ProbeSourceMountCm.Port Cell := fun _ => []
  let decoded := store (bank publicState (blank [] 0) [] []) saved emptyTape
  let mounted := store (bank publicState (blank prep fuel) [] []) saved (ProbeSourceMountCm.finish q)
  obtain ⟨numericWork, first⟩ := EnumeratedFreshNumericCm.exec q.N q.positive q.knobs (ProbePlanNumbersCm.rest q)
    padding (BitYCutoffCm.f k q.N) cutoff
  have installed := entry.subrun first (m := begin q padding) (s := decoded)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
    (by
      rintro (((_ | (_ | b)) | extra) | (_ | dst)) fail
      · cases fail
      · rfl
      · cases b with
        | none => rfl
        | some b => cases b <;> rfl
      · cases extra <;> rfl
      · cases fail
      · cases dst <;> rfl)
  obtain ⟨probeWork, numbers⟩ := ProbeSourceMountCm.exec q
  have ready := probes.subrun numbers (m := decoded) (s := mounted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (((p | (a | (_ | b))) | extra) | (u | dst)) i
      · cases p <;> rfl
      · rfl
      · rfl
      · cases b <;> cases i
      · cases extra <;> rfl
      · cases u; cases i
      · cases dst <;> first | rfl | cases i)
  obtain ⟨built, basisWork, basis, initialized⟩ := SetupFromGeometryCm.exec q.N j cutoff n h fields A fuel
  let u := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
  let header := ScanReader.buffer (FreshAddressTapeCm.header q.N h) []
  let seed := AddressPoolCm.seed q.N n u
  let publicDone := configured q.N j cutoff (FreshSetupPacketCm.payload q.N n h fields u) false
  let mid := tape (.pair header seed)
  let used := bin fields
  let previous := store (bank publicDone (SetupFromGeometryCm.readyBank q.N n h fields A fuel built)
       mid used) saved (ProbeSourceMountCm.finish q)
  let wide := RetimedMainExactSetupCm.readyBank q.N n h fields A fuel B built
  let widened := store (bank publicDone wide mid used) saved (ProbeSourceMountCm.finish q)
  have boot := setup.subrun initialized (m:=mounted) (s:=previous) (fun _=>rfl) (fun _=>rfl) (by
    rintro (_ | (u | p)) fail
    · cases fail
    · cases u; rfl
    · cases p <;> rfl)
  obtain ⟨widthWork, changed⟩ := MainCofinalTailNoiseMountCm.run q B n u previous a b positive floor rest rates rfl rfl rfl rfl rfl
  have out : MainCofinalNoiseMountCm.seedReplace previous (Wave3GPrivateTenMainInputs.sigma q.N B) q.N n u =
      widened := by
    funext i
    rcases i with (((i | ((p | (_ | b)) | (_ | c))) | g) | (e | z))
    · rfl
    · cases p <;> rfl
    · rfl
    · cases b <;> rfl
    · rfl
    · cases c <;> rfl
    · cases g <;> rfl
    · cases e; rfl
    · cases z <;> rfl
  rw [out] at changed
  obtain ⟨final, coins, paid, ran, observed⟩ := resume built basis
  have opened := setupLink.drawRun ran
    (m := bank publicDone wide mid used) (s := bank publicDone final mid used)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b) fail
      · rfl
      · cases fail
      · cases b <;> rfl)
  have sequel := setup.drawRun opened (m := widened)
    (s := store (bank publicDone final mid used) saved (ProbeSourceMountCm.finish q))
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (u | p)) fail
      · cases fail
      · cases u; rfl
      · cases p <;> rfl)
  let work := (((numericWork + 1 + probeWork) + 1 + basisWork) + 1 + widthWork) + 1 + paid
  refine ⟨bank publicDone final mid used, final, coins, work, ?_, fun _ => rfl, observed⟩
  simpa only [block, work, List.nil_append] using (((installed.seq ready).seq boot).seq changed).draw.seq sequel

set_option linter.constructorNameAsVariable false in
theorem exec (q : Query) (padding : ℕ) (B : ℚ)
    (a b : ℕ) (positive : 0 < b) (floor : B = ScheduledThresholdCm.coefficient a b) (rest : T)
    (rates : q.tail.right.left = .pair (num a) (.pair (num b) rest))
    (resume : ∀ built, Coefficients q.N (ProbePlanNumbersCm.degree q) built →
      ∃ final coins ticks, FreshSetupPhaseCm.block.Exec
        (RetimedMainExactSetupCm.readyBank q.N (ProbePlanNumbersCm.degree q)
          (Stage3NumericMountCm.height (ProbePlanNumbersCm.geometry q))
          (Stage3NumericMountCm.fields (ProbePlanNumbersCm.geometry q))
          (ProbePlanNumbersCm.probeWidth q) (FixedCompactProbeBudgetCm.fuel q.N) B built) final coins ticks) :
    ∃ final coins work, block.Exec (begin q padding)
      (store final (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q)) coins work := by
  obtain ⟨final, _, coins, work, ran, _, _⟩ := exec_with q padding B a b positive floor rest rates
    (fun _ _ => True) (fun built certified => by
      obtain ⟨endPhase, used, paid, actual⟩ := resume built certified
      exact ⟨endPhase,used,paid,actual,trivial⟩)
  exact ⟨final,coins,work,ran⟩

end RetimedMainPlannedSetupCm

#print axioms RetimedMainPlannedSetupCm.exec
