module

public import ProbeBookEntryCm
public import Wave3GProbePrefetchMount

public section

/-! Mount a bounded probe prefetch after installing the resident
lookups from the coefficient archive. -/
noncomputable section
namespace ProbeArchiveRunCm

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

open BitTape BitXCode BitYCost
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (Strong OutcomeR)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open BitYSetup (PricedRow)

abbrev Tape := ProbeBookEntryCm.Tape ⊕ Unit

@[expose] def bank (base : Store ProbeBookEntryCm.Tape Cell) (n : ℕ) : Store Tape Cell
  | .inl i => base i
  | .inr _ => Arena.tally n

private def bookLink : Link ProbeBookEntryCm.Tape Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def prefetchLink : Link Wave3GFixedPrefix.Tape Tape where
  toSlot | .inl i => some (.inl (.inl i)) | .inr _ => some (.inr ())
  fromSlot | .inl (.inl i) => some (.inl i) | .inr _ => some (.inr ()) | _ => none
  forward := by
    rintro (slot | right) port h
    · cases h; rfl
    · cases right; cases h; rfl
  backward := by
    rintro ((_ | _) | right) i h
    · cases h; rfl
    · cases h
    · cases right; cases h; rfl

private def readyFlag (view : View Tape Cell) := (view (.inl (.inl .second))).isSome
private def skip := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

def withProbe (probe : Draw.Block Wave3GFixedPrefix.Tape) :=
  (bookLink.subcall ProbeBookEntryCm.block).draw.seq
    (Draw.Block.choose readyFlag (prefetchLink.drawSub probe) skip)

def block := withProbe (Wave3GFixedPrefix.program FreshProbeTapeCm.program)

theorem with_probe {probe : Draw.Block Wave3GFixedPrefix.Tape} {input : Store ProbeBookEntryCm.Tape Cell}
    {header : T} {cap bodyCost price : ℕ} {read : List Bool} {reply : T}
    (installed : ProbeBookEntryCm.block.Exec input (ProbeBookEntryCm.bank (ScanReader.waiting header []) [] []) bodyCost)
    (reached : probe.Exec (Wave3GFixedPrefix.bank (ScanReader.waiting header []) cap)
      (Wave3GFixedPrefix.bank (ScanReader.state read reply false) 0) read price) :
    (withProbe probe).Exec (bank input cap)
      (bank (ProbeBookEntryCm.bank (ScanReader.state read reply false) [] []) 0)
      read (bodyCost + 1 + (price + 2)) := by
  let ready := ProbeBookEntryCm.bank (ScanReader.waiting header []) [] []
  have prepare := bookLink.subrun installed (m := bank input cap) (s := bank ready cap)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | _) unmatched <;> first | rfl | cases unmatched)
  have mounted := prefetchLink.drawRun reached (m := bank ready cap)
    (s := bank (ProbeBookEntryCm.bank (ScanReader.state read reply false) [] []) 0)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl) (by
      rintro ((_ | b) | _) unmatched
      · cases unmatched
      · cases b <;> rfl
      · cases unmatched)
  have branch := Draw.Block.choose_yes (D := skip) (cond := readyFlag) rfl mounted
  simpa only [withProbe, List.nil_append] using prepare.draw.seq branch

section Family

variable {N n m : ℕ}
  (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N))
  (ok : Correct) (A : ℕ)

variable {L K B H W slots : ℕ}

private def headers (N n m A : ℕ) (payload : T) :=
  FreshProbeTapeCm.header N m A (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)

set_option linter.constructorNameAsVariable false in
theorem run (w : Stream) {outs : List (Outcome N (Accepted n))} {rows : List T}
    (valid : List.Forall₂ (OutcomeR N (Strong n)) outs rows) (length : rows.length ≤ slots)
    (nonempty : (AcceptedFieldArchiveCm.accepted outs).length = m + 1)
    (tables : ∀ payload, RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
          (AcceptedFieldArchiveCm.accepted outs) payload →
      Resident P F same a cert ok A (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload) L K ∧
      FreshProbeTapeCm.ReplyFits N m A L B H W (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload))
    (fees : ∀ i, BitYProbeCount.fieldPrice N n A (F i) (a i) 220 K ≤ B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H) :
    let word := BitZFair.readPrefix (FreshProbeTapeCm.cap N m L B H) w
    ∃ book reply work,
      FreshProbeTapeCm.Reply P book reply ∧
      block.Exec (bank (ProbeBookEntryCm.bank (fun _ => [])
        (FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
        (ProbeBookEntryCm.inputPrefix N n A)) (FreshProbeTapeCm.cap N m L B H))
        (bank (ProbeBookEntryCm.bank (ScanReader.state word reply false) [] []) 0) word work ∧
      Draw.Covers w 0 word := by
  intro word
  obtain ⟨payload, _, archiveRows, installed⟩ := ProbeBookEntryCm.setup_exec A valid length nonempty
  obtain ⟨resident, fit⟩ := tables payload archiveRows
  obtain ⟨book, reply, _, _, truth, played, covers⟩ :=
    Wave3GProbePrefetchMount.mounted_probe P F same a cert ok A resident fees source fit w
  exact ⟨book, reply, _, truth, with_probe installed played, covers⟩

end Family
end ProbeArchiveRunCm

#print axioms ProbeArchiveRunCm.run
