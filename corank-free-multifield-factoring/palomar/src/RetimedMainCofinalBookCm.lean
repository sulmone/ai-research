module

public import MainFixedProbeArchiveCm
public import FreshSetupPhaseCm
public import RetimedMainNoiseSetupCm
public import Batteries.Tactic.OpenPrivate
import all FreshSetupPhaseCm

@[expose] public section

/-! The complete physical setup keeps the original Main-width field
archive and opens the compact probes on those very coefficient rows. -/
noncomputable section
namespace RetimedMainCofinalBookCm

open BitTape BitXCode BitYCost
open NativeMixedLedger (FieldSlot)
open NativeInitializedField (Proposal)
open RoughReachedSetupData (ProbeNumbers numbers)
open MainInternalChildLoop (Outcome)
open RoughInitializedSetupPacket (Accepted)
open BitYSetup.Field (InitR Strong OutcomeR baseForm)
open BitYProbeCount (Correct)
open BitYFamily (Resident)
open BitYSetup (PricedRow)
open FreshSetupPhaseCm (block bank output Tape)
open private addressLink probeLink live skip keepArchive reverse_rows from FreshSetupPhaseCm

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

section Family

variable {σ N n M m A D K W fields Q r L V B H : ℕ} [NeZero N] {u middle base : T}
variable (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N)) (ok : Correct)

set_option linter.constructorNameAsVariable false in
theorem observed (w : Stream) (init : InitR n (baseForm N n) u)
    (left : Call u (num Q) middle A) (right : Call middle (num r) base D)
    (calls : ∀ i, Call base (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : RetimedMainNoiseSlotCm.ReplyFits σ N n Q r A D K u W)
    (big : 64 ≤ N.size) (degreeBound : 2 * (n + 2) ≤ N.size)
    (coeff : ∀ i j, ((P i).form j).natAbs ≤ N)
    {bits rest tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (coins : Draw.Covers w 0 bits)
    (chosen : (FreshAddressTapeCm.reader N M).read bits = some (.row (Q,r), rest))
    (pool : RetimedMainNoisePoolCm.poolRun σ (baseForm N n) Q r fields rest = some (outs, tail))
    (nonempty : (AcceptedFieldArchiveCm.accepted outs.reverse).length = m + 1)
    (tables : ∀ payload, RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
          (AcceptedFieldArchiveCm.accepted outs.reverse) payload →
      Resident P F same a cert ok A (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload) L V)
    (fees : ∀ i, BitYProbeCount.fieldPrice N n A (F i) (a i) 220 V ≤ B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H)
    (fuel : ℕ) (enough : Wave3GCompactProbeMount.cap N m L B H ≤ fuel) :
    ∃ used probeBits book probeTail rows work,
      probeBits = BitZFair.readPrefix fuel (Fair.drop used.length w) ∧
      used.length = bits.length-tail.length ∧
      (FreshProbeTapeCm.reader P ok).read probeBits = some (book,probeTail) ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs rows ∧
      Draw.Covers w 0 (used ++ probeBits) ∧
      block.Exec (bank (AddressPoolCm.bank
        (ScanReader.waiting (FreshAddressTapeCm.header N M) []) (RetimedMainNoiseAddressCm.seed σ N n u) fields [])
        (ProbeBookEntryCm.inputPrefix N n A) fuel)
        (output (RetimedMainNoiseSlotCm.header σ N n Q r u)
          (ScanReader.state probeBits (Wave3GCompactProbeMount.encoded P book) false)
          (LiveSharedPoolCm.archiveRows rows []))
        (used ++ probeBits) work := by
  obtain ⟨addr, kept, physicalRows, split, linked, mounted⟩ :=
    RetimedMainNoiseAddressCm.row_exec init left right calls fit chosen pool
  let inputPrefix := ProbeBookEntryCm.inputPrefix N n A
  let h := RetimedMainNoiseSlotCm.header σ N n Q r u
  let start := AddressPoolCm.bank (ScanReader.waiting (FreshAddressTapeCm.header N M) [])
    (RetimedMainNoiseAddressCm.seed σ N n u) fields []
  let initialArchive := LiveSharedPoolCm.archiveRows physicalRows []
  let ready := LiveSharedPoolCm.idle h 0 initialArchive
  have first := addressLink.drawRun mounted
    (m := bank start inputPrefix fuel) (s := bank ready inputPrefix fuel)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | (_ | b)) inactive
      · cases inactive
      · rfl
      · cases b <;> rfl)
  have archive : FieldArchiveDecodeCm.archive (physicalRows.reverse.map fun y => .pair y .nil) =
      initialArchive := by
    simp only [initialArchive, FieldArchiveDecodeCm.archive, LiveSharedPoolCm.archiveRows,
      List.flatMap_map, List.append_nil]
    rfl
  have reached := reverse_rows linked
  have count : physicalRows.reverse.length ≤ fields := by
    rw [List.length_reverse, ← linked.length_eq, RetimedMainNoisePoolCm.length_eq pool]
  let suffix := Fair.drop (addr ++ kept).length w
  let probeBits := BitZFair.readPrefix fuel suffix
  obtain ⟨book, probeTail, _, seen, more, read⟩ :=
    MainFixedProbeArchiveCm.run P F same a cert ok A suffix reached count nonempty tables fees source
      big degreeBound coeff fuel enough
  let reply := Wave3GCompactProbeMount.encoded P book
  let retained := bank ready inputPrefix fuel initialArchive
  have save := Block.copy_exec (m := bank ready inputPrefix fuel) (s := retained)
    (a := initialArchive) (.inl (.inr (some true)) : Tape) (.inr none) (by decide)
    rfl rfl rfl (by
      rintro (_ | (_ | b)) other
      · rfl
      · exact (other rfl).elim
      · cases b <;> rfl)
  rw [archive] at read
  have later := probeLink.drawRun read (m := retained)
    (s := output h (ScanReader.state probeBits reply false) initialArchive)
    (by rintro ((i | b) | x); rfl; cases b <;> rfl; cases x; rfl)
    (by rintro ((i | b) | x); rfl; cases b <;> rfl; cases x; rfl)
    (by
      rintro ((i | (_ | b)) | (_ | extension)) inactive
      · cases inactive
      · rfl
      · cases b <;> first | rfl | cases inactive
      · rfl
      · cases extension <;> cases inactive)
  have probes := save.draw.seq later
  rw [List.nil_append] at probes
  have go := Draw.Block.choose_yes (D := skip) (cond := live) rfl probes
  have whole := first.seq go
  have prefixLaw : Draw.Covers w 0 (addr ++ kept) := by
    rw [split] at coins
    exact (Draw.covers_append.mp coins).1
  have suffixLaw : Draw.Covers w (0 + (addr ++ kept).length) probeBits :=
    by simpa only [Nat.add_zero, Nat.zero_add] using (Fair.covers_drop _ _ _ _).mp more
  have consumed : (addr++kept).length=bits.length-tail.length := by
    simp only [split, List.length_append, Nat.add_sub_cancel]
  exact ⟨addr ++ kept, probeBits, book, probeTail, physicalRows, _, rfl, consumed, seen, linked,
    Draw.covers_append.mpr ⟨prefixLaw, suffixLaw⟩, whole⟩

end Family
end RetimedMainCofinalBookCm

#print axioms RetimedMainCofinalBookCm.observed
