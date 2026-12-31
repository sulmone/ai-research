/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideProbeBookInitialFlagCm
public import CompactProbeArchiveCm
public import MainFixedProbePaidCm
public import CofinalOversampledWideFirstCoreCm
public import CofinalPublicCutCancellationCm
public import CofinalScheduledCandidateCm
public import CofinalScheduleBudgetSplitCm
public import Batteries.Tactic.OpenPrivate
import all CompactProbeArchiveCm
import all CompactCandidateGuardCm
import all CofinalClockedGuardCm
import all CofinalPrepareReceiptsCm
import all CofinalWideFirstMainFactorMountCm
import all FreshProbeTapeCm
import all ProbeArchiveRunCm

@[expose] public section

/-! 1. Padded `WideFixedProbeArchive` execution at any fixed horizon `fuel`
(such as `FixedCompactProbeBudgetCm.fuel N`) covering `cap N m L B H`,
for GroupedAux and Wide setup mounts.
2. Oversampled Wide-first winning cut cancellation (`oversample_winning_observed`),
adapting `CofinalWideFirstWinningClockCm.observed` to `CofinalOversampledWideFirstCoreCm`. -/
noncomputable section
namespace Wave3GFixedProbeMountCm

set_option autoImplicit false
set_option maxRecDepth 39500
set_option maxHeartbeats 8500000

open BitTape BitXCode BitYBackend
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open BitYSetup (PricedRow)
open ProbeArchiveRunCm (bank)
open ScheduledNativeClockCm (generator packedIndex cutoff generator_index)
open CofinalScheduleBudgetSplitCm (publicBudget)
open private extend_exec from CompactProbeArchiveCm

section FixedProbe

variable {N n m : ℕ}
  (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N))
  (ok : Correct) (A : ℕ)

set_option linter.constructorNameAsVariable false in
theorem wide_fixed_probe_archive {L K B H slots : ℕ} (w : Stream) (flags : List Cell)
    {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ slots)
    (nonempty : (AcceptedFieldArchiveCm.accepted outs).length = m + 1)
    (tables : ∀ payload, RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
          (AcceptedFieldArchiveCm.accepted outs) payload →
      Resident P F same a cert ok A (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload) L K)
    (fees : ∀ i, BitYProbeCount.fieldPrice N n A (F i) (a i) 220 K ≤ B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H)
    (big : 64 ≤ N.size) (degrees : 2 * (n + 2) ≤ N.size)
    (coeff : ∀ i t, ((P i).form t).natAbs ≤ N) (fuel : ℕ)
    (enough : Wave3GCompactProbeMount.cap N m L B H ≤ fuel) :
    let word := BitZFair.readPrefix fuel w
    ∃ book tail work,
      (FreshProbeTapeCm.reader P ok).read word = some (book, tail) ∧ Draw.Covers w 0 word ∧
      CompactProbeArchiveCm.block.Exec (bank (ProbeBookEntryCm.bank (Pair.setup [] [] [] flags)
        (FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
        (ProbeBookEntryCm.inputPrefix N n A)) fuel)
        (bank (ProbeBookEntryCm.bank
          (ScanReader.state word (Wave3GCompactProbeMount.encoded P book) false) [] []) 0)
        word work := by
  intro word
  obtain ⟨payload, _, archiveRows, installed⟩ := WideProbeBookInitialFlagCm.setup A flags valid length nonempty
  have res := tables payload archiveRows
  obtain ⟨book, tail, read, played, covers⟩ :=
    MainFixedProbePaidCm.mounted P F same a cert ok A res fees source big (fun _ => degrees) coeff w fuel enough
  have wrap := extend_exec N m A fuel (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  have prefetched := wrap.draw.seq played
  rw [List.nil_append] at prefetched
  exact ⟨book, tail, _, read, covers, ProbeArchiveRunCm.with_probe installed prefetched⟩

end FixedProbe

def source (N k : ℕ) := CofinalClockedBoundedCm.input generator N k

theorem oversample_winning_observed (narrow trim : Draw.Block CofinalWinningDriverCm.Tape)
    {X : ℕ → Type} {body : Cost X} {N k d : ℕ} (witness : X N)
    {privateOut : Store PlannedPrivateEntryCm.Tape Cell}
    {privateCoins publicBits winningCoins tail : List Bool}
    {privateWork candidateWork : ℕ}
    (privateRun : ScheduledPrivateOversampleEntryCm.block.Exec
      (OriginalScheduledPrivateCm.blank (source N k)) privateOut privateCoins privateWork)
    (winner : (CofinalOversampledWideFirstCoreCm.candidate narrow trim).Exec (source N k)
      (Compact.output N (some d)) winningCoins candidateWork)
    (same : privateCoins ++ publicBits = winningCoins ++ tail)
    (safe : BitXHeap.Safe N d)
    (measured : candidateWork ≤ 2 * body N witness + 2)
    (clock : CofinalScheduledWorkCm.guardBound k body N witness ≤ publicBudget k N) :
    (CofinalPublicWinningTailCm.finish (CofinalOversampledWideFirstCoreCm.checked narrow trim)
      (CofinalOversampledWideFirstCoreCm.landing narrow trim (source N k) privateOut)
      (publicBudget k N)).read publicBits = some (true, tail) := by
  let C := CofinalOversampledWideFirstCoreCm.checked narrow trim
  let publicStart := CofinalOversampledWideFirstCoreCm.landing narrow trim (source N k) privateOut
  let final := Block.fill C.raw.Aux (Compact.output N (some d))
  have called : (CofinalOversampledWideFirstCoreCm.candidate narrow trim).Exec
      (Compact.source N (packedIndex k N) (cutoff k N))
      (Compact.output N (some d)) winningCoins candidateWork := by
    simpa only [source, CofinalClockedBoundedCm.input, generator_index] using winner
  have checked := CompactCandidateGuardBillCm.winner (N := N) (d := d) rfl called rfl safe
  have reached : C.raw.Exec (source N k) (Compact.output N (some d)) winningCoins
      (CompactCandidateGuardBillCm.bill N (Compact.output N (some d)) candidateWork) := by
    simpa only [C, CofinalOversampledWideFirstCoreCm.checked, CofinalClockedGuardCm.checked,
      CofinalClockedGuardCm.raw, CofinalGuardedCandidateCm.beforeCheck, CompactCandidateGuardCm.block,
      source, CofinalClockedBoundedCm.input, generator_index] using checked
  have paid := CompactCandidateGuardBillCm.source_bound called
  have enough : CompactCandidateGuardBillCm.bill N (Compact.output N (some d)) candidateWork ≤
      publicBudget k N := by
    apply paid.trans
    apply Nat.le_trans _ clock
    unfold CofinalScheduledWorkCm.guardBound
    omega
  have prefixRun : Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (source N k))
      publicStart.pc publicStart.store privateCoins
      (CofinalNativePrivateLandingCm.prefixFee (source N k) privateWork) :=
    CofinalOversampledWideFirstCoreCm.raw_reached narrow trim privateRun
  have whole : Draw.Runs C.raw.rule C.raw.start (Block.fill C.raw.Aux (source N k))
      C.raw.done final winningCoins
      (CompactCandidateGuardBillCm.bill N (Compact.output N (some d)) candidateWork) :=
    reached
  exact CofinalPublicCutCancellationCm.finish_of_whole C publicStart (publicBudget k N)
    prefixRun whole same enough rfl

end Wave3GFixedProbeMountCm

#print axioms Wave3GFixedProbeMountCm.wide_fixed_probe_archive
#print axioms Wave3GFixedProbeMountCm.oversample_winning_observed
