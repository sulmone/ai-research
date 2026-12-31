module

public import ProbeArchiveRunCm
public import Wave3GCompactProbePaid

public section

/-! Install the accepted field archive and write the compact prime/root
book using one fixed fair prefix and one physical probe call. -/
noncomputable section
namespace CompactProbeArchiveCm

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

set_option maxRecDepth 36000
set_option maxHeartbeats 4200000

private def headerBody : T :=
  let old := T.arg.snd
  let extra := T.mk old.snd.snd.snd.snd.snd.fst old.snd.fst
  .mk (.mk (.literal (.bits [])) (.mk old extra)) (.literal (.bit true))

private def headerProgram : T := .pair headerBody .nil

private def headerLink : Link Pair.Port Wave3GFixedPrefix.Tape where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i port hit; cases hit; rfl
  backward := by rintro (_ | _) i hit <;> cases hit; rfl

private def extend := headerLink.subcall (TreeIO.body headerProgram)

private theorem extend_exec (N m A count : ℕ) (d p f y : T) :
    let old := ScanReader.buffer (FreshProbeTapeCm.header N m A d p f y) []
    let next := ScanReader.buffer (Wave3GCompactProbeMount.header N m A d p f y) []
    extend.Exec (Wave3GFixedPrefix.bank (TreeIO.state old true) count)
      (Wave3GFixedPrefix.bank (TreeIO.state next true) count)
      (TreeIO.bill headerProgram old next true 40) := by
  intro old next
  have call : BitYCost.Call headerProgram old (.pair next (.bit true)) 40 := by
    apply BitYCost.Call.body
    have a : BitYCost.Within .arg (TreeIO.frame headerBody old .nil) old 2 := BitYCost.Within.arg
    have h := a.right
    have row := h.mk (h.right.right.right.right.right.left.mk h.right.left)
    exact ((BitYCost.Within.literal.mk row).mk BitYCost.Within.literal).mono (by decide)
  exact headerLink.subrun (TreeIO.one call) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | _) hit <;> first | rfl | cases hit)

def probe := extend.draw.seq (Wave3GFixedPrefix.program Wave3GCompactProbeMount.program)
def block := ProbeArchiveRunCm.withProbe probe

variable {N n m : ℕ}
  (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N))
  (ok : Correct) (A : ℕ)

set_option linter.constructorNameAsVariable false in
theorem run {L K B H slots : ℕ} (w : Stream)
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
      block.Exec (bank (ProbeBookEntryCm.bank (fun _ => [])
        (FieldArchiveDecodeCm.archive (rows.map fun y => .pair y .nil))
        (ProbeBookEntryCm.inputPrefix N n A)) count)
        (bank (ProbeBookEntryCm.bank
          (ScanReader.state word (Wave3GCompactProbeMount.encoded P book) false) [] []) 0)
        word work := by
  intro count word
  obtain ⟨payload, _, archiveRows, installed⟩ := ProbeBookEntryCm.setup_exec A valid length nonempty
  have res := tables payload archiveRows
  obtain ⟨book, tail, read, played, covers⟩ :=
    Wave3GCompactProbePaid.mounted P F same a cert ok A res fees source big (fun _ => degrees) coeff w
  have wrap := extend_exec N m A count (SharedProbeTablesCm.degrees N n payload)
    (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
    (SharedProbeTablesCm.sizes N n payload)
  have prefetched := wrap.draw.seq played
  rw [List.nil_append] at prefetched
  exact ⟨book, tail, _, read, covers, ProbeArchiveRunCm.with_probe installed prefetched⟩

end CompactProbeArchiveCm

#print axioms CompactProbeArchiveCm.run
