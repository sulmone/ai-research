module

public import RetimedMainCofinalResumeCm
public import ScheduledRetimedMainPlannedSetupCm

@[expose] public section

/-! Fill the cofinal setup continuation with the actual retimed Main
field archive and the compact book at the plan's fixed probe horizon. -/
noncomputable section
namespace ScheduledRetimedMainCofinalResumeCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughInitializedSetupPacket (Accepted)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR baseForm)
open BitYFamily (Resident)
open BitYProbeCount (Correct)
open BitYBaseCalls (Coefficients initBody initCost fee)
open ProbePlanNumbersCm (Query)

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 5100000

open RetimedMainCofinalResumeCm (degree height fields probes fuel reached)

set_option linter.constructorNameAsVariable false in
theorem exec (q : Query) [NeZero q.N] (padding : ℕ) (B : ℚ) (a b : ℕ)
    (positive : 0 < b) (floor : B = ScheduledThresholdCm.coefficient a b) (restPlan : T)
    (rates : q.tail.right.left = .pair (num a) (.pair (num b) restPlan))
    {Q r W L V probeBudget H m : ℕ} (w : Stream)
    (P : FieldSlot m → Proposal q.N (degree q)) (F : FieldSlot m → FieldIncidences.Form (degree q+2))
    (same : ∀ i, F i = (P i).form) (nums : FieldSlot m → ProbeNumbers)
    (cert : ∀ i, nums i = numbers (P i) (LateUniformProbeFamily.width q.N)) (ok : Correct)
    (big : 64 ≤ q.N.size) (dimension : 2*(degree q+2) ≤ q.N.size)
    (coeff : ∀ i j, ((P i).form j).natAbs ≤ q.N)
    (fit : ∀ built, Coefficients q.N (degree q) built →
      RetimedMainNoiseSlotCm.ReplyFits (RetimedMainExactSetupCm.sigma q.N B) q.N (degree q) Q r
        (probes q) (initCost q.N (degree q) Q r) (fee q.N (degree q) Q r+60)
        (.pair (.lam initBody) (FreshSeedMountCm.config (degree q) built)) W)
    {bits rest tail : List Bool} {outs : List (Outcome q.N (Accepted (degree q)))}
    (cover : Draw.Covers w 0 bits)
    (address : (FreshAddressTapeCm.reader q.N (height q)).read bits = some (.row (Q,r),rest))
    (pool : RetimedMainNoisePoolCm.poolRun (RetimedMainExactSetupCm.sigma q.N B)
        (baseForm q.N (degree q)) Q r (fields q) rest = some (outs,tail))
    (nonempty : (AcceptedFieldArchiveCm.accepted outs.reverse).length = m+1)
    (tables : ∀ payload, RL (PricedRow (degree q) (BitYProbeCount.access (degree q+3)+20))
        (AcceptedFieldArchiveCm.accepted outs.reverse) payload →
      Resident P F same nums cert ok (probes q) (SharedProbeTablesCm.degrees q.N (degree q) payload)
        (SharedProbeTablesCm.proposals q.N (degree q) payload) (SharedProbeTablesCm.coeffs q.N (degree q) payload)
        (SharedProbeTablesCm.sizes q.N (degree q) payload) L V)
    (fees : ∀ i, BitYProbeCount.fieldPrice q.N (degree q) (probes q) (F i) (nums i) 220 V ≤ probeBudget)
    (source : ∀ i, BitProbePaidCursor.fieldCap (probes q) q.N (F i) (nums i) ≤ H)
    (enough : Wave3GCompactProbeMount.cap q.N m L probeBudget H ≤ fuel q) :
    ∃ (state : Store PlannedCompactSetupCm.Core Cell) (phase : Store FreshSetupPhaseCm.Tape Cell)
      (coins : List Bool) (work : ℕ),
      RetimedMainPlannedSetupCm.block.Exec (ScheduledCompactSetupCm.begin q padding)
        (PlannedCompactSetupCm.store state (ProbeSourceMountCm.saved q) (ProbeSourceMountCm.finish q)) coins work ∧
      (∀ i, state (.inl (.inr i)) = phase i) ∧ Draw.Covers w 0 coins ∧ reached q B Q r P ok outs w phase coins := by
  apply ScheduledRetimedMainPlannedSetupCm.exec_with q padding B a b positive floor restPlan rates
    (fun phase coins => Draw.Covers w 0 coins ∧ reached q B Q r P ok outs w phase coins)
  intro built good
  obtain ⟨initialized, leftSeed, readySeed, left, right, charged⟩ := FreshSeedMountCm.callbacks good Q r
  have positiveA : 1 ≤ probes q := le_rfl
  obtain ⟨used, proofBits, book, spare, rows, work, exactWord, _, found, packed, covered, ran⟩ :=
    RetimedMainCofinalBookCm.observed P F same nums cert ok w initialized (left.mono positiveA)
      right charged (fit built good) big dimension coeff cover address pool nonempty tables fees source (fuel q) enough
  exact ⟨_,used++proofBits,work,ran,covered,built,used,proofBits,book,spare,rows,
    good,rfl,exactWord,found,packed,rfl⟩

end ScheduledRetimedMainCofinalResumeCm

#print axioms ScheduledRetimedMainCofinalResumeCm.exec
