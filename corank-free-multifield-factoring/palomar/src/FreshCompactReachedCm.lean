/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FreshSetupEntryCm
public import Batteries.Tactic.OpenPrivate
import all FreshSetupEntryCm

@[expose] public section

/-! Keep the exact reached setup store, book and cost split at the
compact entry boundary. The probe stage returns its own prefix on
the same stream as the address and coefficient draws. -/
noncomputable section
namespace FreshCompactReachedCm

open BitTape BitXCode BitYCost
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open BitYSetup (PricedRow)
open BitYSetup.Field (Strong OutcomeR)
open BitYFamily (Resident)
open BitYProbeCount (Correct)
open BitYBaseCalls (Coefficients initBody initCost fee)
open FreshSetupBootCm (Knobs configured)
open FreshSetupEntryCm (bank full blank)
open private setupLink from FreshSetupEntryCm

set_option maxRecDepth 42000
set_option maxHeartbeats 5000000

/-- Preserve the public boot state and the untouched setup scratch
words while running the physically prepared setup body. -/
theorem continue_setup (knobs : Knobs) {input : Store FreshSetupEntryCm.Tape Cell}
    {publicState : Store Compact.Stack Cell} {prepared finished : Store FreshSetupPhaseCm.Tape Cell}
    {middle counter : List Cell} {bits : List Bool} {bootCost setupCost : ℕ}
    (boot : (FreshSetupEntryCm.block knobs).Exec input (bank publicState prepared middle counter) bootCost)
    (setup : FreshSetupPhaseCm.block.Exec prepared finished bits setupCost) :
    (full knobs).Exec input (bank publicState finished middle counter) bits (bootCost + 1 + setupCost) := by
  have linked := setupLink.drawRun setup
    (m := bank publicState prepared middle counter) (s := bank publicState finished middle counter)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro ((_ | _) | b) h
      · rfl
      · cases h
      · cases b <;> rfl)
  simpa only [full, List.nil_append] using boot.draw.seq linked

variable {N k A D K W fields Q r L V B H m : ℕ} [NeZero N]

set_option linter.constructorNameAsVariable false in
theorem installed (knobs : Knobs) (pos : 0 < N) (w : Stream) (nonzeroA : 1 ≤ A)
    (Dexact : D = initCost N (Stage3NumericMountCm.degree (knobs.query N pos) - 2) Q r)
    (Kexact : K = fee N (Stage3NumericMountCm.degree (knobs.query N pos) - 2) Q r + 60)
    (fieldCount : fields = Stage3NumericMountCm.fields (knobs.query N pos))
    {n height : ℕ}
    (ndegree : n = Stage3NumericMountCm.degree (knobs.query N pos) - 2)
    (hheight : height = Stage3NumericMountCm.height (knobs.query N pos))
    (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
    (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
    (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N))
    (ok : Correct) (big : 64 ≤ N.size) (degrees : 2 * (n + 2) ≤ N.size)
    (coeff : ∀ i j, ((P i).form j).natAbs ≤ N)
    (fit : ∀ built, Coefficients N n built →
      SharedSlotTapeCm.ReplyFits N n Q r A D K (.pair (.lam initBody) (FreshSeedMountCm.config n built)) W)
    {bits rest tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (covered : Draw.Covers w 0 bits)
    (address : (FreshAddressTapeCm.reader N height).read bits = some (.row (Q,r), rest))
    (pool : SharedRootDrawCm.poolRun (BitYSetup.Field.baseForm N n) Q r fields rest = some (outs, tail))
    (nonempty : (AcceptedFieldArchiveCm.accepted outs.reverse).length = m + 1)
    (tables : ∀ payload, RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
          (AcceptedFieldArchiveCm.accepted outs.reverse) payload →
      Resident P F same a cert ok A (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload) L V)
    (fees : ∀ i, BitYProbeCount.fieldPrice N n A (F i) (a i) 220 V ≤ B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H) :
    let probeFuel := Wave3GCompactProbeMount.cap N m L B H
    let index := BitTapeClockCm.packedIndex k N
    let cutoff := BitYCutoffCm.f k N
    ∃ built book rawRows used probeBits bootCost setupCost,
      Coefficients N n built ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs rawRows ∧
      probeBits = BitZFair.readPrefix probeFuel (Fair.drop used.length w) ∧
      Draw.Covers w 0 (used ++ probeBits) ∧
      let closure := T.pair (.lam initBody) (FreshSeedMountCm.config n built)
      let setupPacket := FreshSetupPacketCm.payload N n height fields closure
      let header := ScanReader.buffer (FreshAddressTapeCm.header N height) []
      let seed := AddressPoolCm.seed N n closure
      let resident := FreshSetupPhaseCm.output (SharedSlotTapeCm.header N n Q r closure)
        (ScanReader.state probeBits (Wave3GCompactProbeMount.encoded P book) false)
        (LiveSharedPoolCm.archiveRows rawRows [])
      (full knobs).Exec
        (bank (Compact.source N index cutoff) (blank (ProbeBookEntryCm.inputPrefix N n A) probeFuel) [] [])
        (bank (configured N index cutoff setupPacket false) resident
          (TreeIO.tape (.pair header seed)) (Compact.bin fields))
        (used ++ probeBits) (bootCost + 1 + setupCost) := by
  subst n
  subst height
  subst fields
  subst D
  subst K
  intro probeFuel index cutoff
  obtain ⟨built, bootCost, certified, boot⟩ := FreshSetupEntryCm.exec knobs N k pos A probeFuel
  obtain ⟨initialized, first, final, left, right, charged⟩ := FreshSeedMountCm.callbacks certified Q r
  obtain ⟨used, probeBits, book, rows, work, exactBits, rowMatch, covers, setup⟩ :=
    FreshSetupPhaseCm.row_exec P F same a cert ok w initialized (left.mono nonzeroA)
      right charged (fit built certified) big degrees coeff covered address pool nonempty tables fees source
  exact ⟨built, book, rows, used, probeBits, bootCost, work, certified, rowMatch, exactBits,
    covers, continue_setup knobs boot setup⟩

end FreshCompactReachedCm

#print axioms FreshCompactReachedCm.continue_setup
#print axioms FreshCompactReachedCm.installed
