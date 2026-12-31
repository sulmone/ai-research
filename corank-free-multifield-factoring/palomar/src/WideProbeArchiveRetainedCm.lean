/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WideProbeBookInitialFlagCm
public import CompactProbeArchiveCm
public import Batteries.Tactic.OpenPrivate
import all CompactProbeArchiveCm

@[expose] public section

/-! Execute the unchanged compact archive reader with the already live
fresh setup flag and the same unread probe stream. -/
noncomputable section
namespace WideProbeArchiveRetainedCm

open BitTape BitXCode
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
open private extend_exec from CompactProbeArchiveCm

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 5000000

variable {N n m : ℕ}
  (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N))
  (ok : Correct) (A : ℕ)

set_option linter.constructorNameAsVariable false in
theorem run {L K B H slots : ℕ} (w : Stream) (flags : List Cell)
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
    (coeff : ∀ i t, ((P i).form t).natAbs ≤ N) :
    let count := Wave3GCompactProbeMount.cap N m L B H
    let word := BitZFair.readPrefix count w
    ∃ book tail work,
      (FreshProbeTapeCm.reader P ok).read word = some (book,tail) ∧ Draw.Covers w 0 word ∧
      CompactProbeArchiveCm.block.Exec (bank (ProbeBookEntryCm.bank (Pair.setup [] [] [] flags)
        (FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
        (ProbeBookEntryCm.inputPrefix N n A)) count)
        (bank (ProbeBookEntryCm.bank
          (ScanReader.state word (Wave3GCompactProbeMount.encoded P book) false) [] []) 0)
        word work := by
  intro count word
  obtain ⟨payload, _, archiveRows, installed⟩ := WideProbeBookInitialFlagCm.setup A flags valid length nonempty
  have res := tables payload archiveRows
  obtain ⟨book, tail, read, played, covers⟩ :=
    Wave3GCompactProbePaid.mounted P F same a cert ok A res fees source big (fun _ => degrees) coeff w
  have wrap := extend_exec N m A count (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  have prefetched := wrap.draw.seq played
  rw [List.nil_append] at prefetched
  exact ⟨book, tail, _, read, covers, ProbeArchiveRunCm.with_probe installed prefetched⟩

end WideProbeArchiveRetainedCm

#print axioms WideProbeArchiveRetainedCm.run
