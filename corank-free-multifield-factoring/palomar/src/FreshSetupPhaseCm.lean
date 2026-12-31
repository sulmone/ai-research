module

public import CompactProbeArchiveCm

public section

/-! The live address and coefficient pool pass their physical archive
directly to the resident probe stage. -/
noncomputable section
namespace FreshSetupPhaseCm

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

set_option maxRecDepth 38000
set_option maxHeartbeats 4800000

abbrev Tape := LiveSharedPoolCm.Tape ⊕ Option Bool

@[expose] def bank (a : Store LiveSharedPoolCm.Tape Cell) (prep : List Cell) (fuel : ℕ)
    (saved : List Cell := []) : Store Tape Cell
  | .inl i => a i
  | .inr none => saved
  | .inr (some false) => prep
  | .inr (some true) => Arena.tally fuel

private def addressLink : Link LiveSharedPoolCm.Tape Tape where
  toSlot p := some (.inl p)
  fromSlot | .inl p => some p | _ => none
  forward := by intro i port h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def probeLink : Link ProbeArchiveRunCm.Tape Tape where
  toSlot
    | .inl (.inl i) => some (.inl (.inl i))
    | .inl (.inr false) => some (.inl (.inr (some true)))
    | .inl (.inr true) => some (.inr (some false))
    | .inr _ => some (.inr (some true))
  fromSlot
    | .inl (.inl i) => some (.inl (.inl i))
    | .inl (.inr (some true)) => some (.inl (.inr false))
    | .inr (some false) => some (.inl (.inr true))
    | .inr (some true) => some (.inr ())
    | .inr none => none
    | _ => none
  forward := by
    rintro ((i | b) | tail) port h
    · cases h; rfl
    · cases b <;> cases h <;> rfl
    · cases tail; cases h; rfl
  backward := by
    rintro ((i | (_ | inner)) | (_ | outer)) p h
    · cases h; rfl
    · cases h
    · cases inner <;> cases h; rfl
    · cases h
    · cases outer <;> cases h <;> rfl

private def live (view : View Tape Cell) := (view (.inl (.inr none))).isNone
private def skip := (Order.Control.one (fun (_ : View Tape Cell) _ => .stay)).draw

private def keepArchive := Block.copy (.inl (.inr (some true)) : Tape) (.inr none) (by decide)

def block := (addressLink.drawSub AddressPoolCm.block).seq
  (Draw.Block.choose live (keepArchive.draw.seq (probeLink.drawSub CompactProbeArchiveCm.block)) skip)

@[expose] def output (h : T) (verdict : Store Pair.Port Cell) (originalFields : List Cell) : Store Tape Cell :=
  bank (LiveSharedPoolCm.stored verdict h 0 []) [] 0 originalFields

private theorem append_rows {α β : Type} {R : α → β → Prop}
    {xs us : List α} {ys vs : List β} (h : List.Forall₂ R xs ys) (t : List.Forall₂ R us vs) :
    List.Forall₂ R (xs ++ us) (ys ++ vs) := by
  induction h with
  | nil => exact t
  | cons head _ ih => exact .cons head ih

private theorem reverse_rows {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    List.Forall₂ R xs.reverse ys.reverse := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih =>
    simpa only [List.reverse_cons] using append_rows ih (.cons hd .nil)

section Family

variable {N n M m A D K W fields Q r L V B H : ℕ} [NeZero N] {u middle base : T}
variable (P : FieldSlot m → Proposal N n) (F : FieldSlot m → FieldIncidences.Form (n + 2))
  (same : ∀ i, F i = (P i).form) (a : FieldSlot m → ProbeNumbers)
  (cert : ∀ i, a i = numbers (P i) (LateUniformProbeFamily.width N)) (ok : Correct)

set_option linter.constructorNameAsVariable false in
theorem row_exec (w : Stream) (init : InitR n (baseForm N n) u)
    (left : Call u (num Q) middle A) (right : Call middle (num r) base D)
    (calls : ∀ i, Call base (num i.val) (integer (baseForm N n Q r i)) K)
    (fit : SharedSlotTapeCm.ReplyFits N n Q r A D K u W)
    (big : 64 ≤ N.size) (degreeBound : 2 * (n + 2) ≤ N.size)
    (coeff : ∀ i j, ((P i).form j).natAbs ≤ N)
    {bits rest tail : List Bool} {outs : List (Outcome N (Accepted n))}
    (coins : Draw.Covers w 0 bits)
    (chosen : (FreshAddressTapeCm.reader N M).read bits = some (.row (Q,r), rest))
    (pool : SharedRootDrawCm.poolRun (baseForm N n) Q r fields rest = some (outs, tail))
    (nonempty : (AcceptedFieldArchiveCm.accepted outs.reverse).length = m + 1)
    (tables : ∀ payload, RL (PricedRow n (BitYProbeCount.access (n + 3) + 20))
          (AcceptedFieldArchiveCm.accepted outs.reverse) payload →
      Resident P F same a cert ok A (SharedProbeTablesCm.degrees N n payload)
        (SharedProbeTablesCm.proposals N n payload) (SharedProbeTablesCm.coeffs N n payload)
        (SharedProbeTablesCm.sizes N n payload) L V)
    (fees : ∀ i, BitYProbeCount.fieldPrice N n A (F i) (a i) 220 V ≤ B)
    (source : ∀ i, BitProbePaidCursor.fieldCap A N (F i) (a i) ≤ H) :
    ∃ used probeBits book rows work,
      probeBits = BitZFair.readPrefix (Wave3GCompactProbeMount.cap N m L B H) (Fair.drop used.length w) ∧
      List.Forall₂ (OutcomeR N (Strong n)) outs rows ∧
      Draw.Covers w 0 (used ++ probeBits) ∧
      block.Exec (bank (AddressPoolCm.bank
        (ScanReader.waiting (FreshAddressTapeCm.header N M) []) (AddressPoolCm.seed N n u) fields [])
        (ProbeBookEntryCm.inputPrefix N n A) (Wave3GCompactProbeMount.cap N m L B H))
        (output (SharedSlotTapeCm.header N n Q r u)
          (ScanReader.state probeBits (Wave3GCompactProbeMount.encoded P book) false)
          (LiveSharedPoolCm.archiveRows rows []))
        (used ++ probeBits) work := by
  obtain ⟨addr, kept, physicalRows, split, linked, mounted⟩ :=
    AddressPoolCm.row_exec init left right calls fit chosen pool
  let fuel := Wave3GCompactProbeMount.cap N m L B H
  let inputPrefix := ProbeBookEntryCm.inputPrefix N n A
  let h := SharedSlotTapeCm.header N n Q r u
  let start := AddressPoolCm.bank (ScanReader.waiting (FreshAddressTapeCm.header N M) [])
    (AddressPoolCm.seed N n u) fields []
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
    rw [List.length_reverse, ← linked.length_eq, (SharedRootDrawCm.pool_consumed pool).2]
  let suffix := Fair.drop (addr ++ kept).length w
  let probeBits := BitZFair.readPrefix fuel suffix
  obtain ⟨book, _, _, _, more, read⟩ :=
    CompactProbeArchiveCm.run P F same a cert ok A suffix reached count nonempty tables fees source
      big degreeBound coeff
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
  exact ⟨addr ++ kept, probeBits, book, physicalRows, _, rfl, linked,
    Draw.covers_append.mpr ⟨prefixLaw, suffixLaw⟩, whole⟩

end Family
end FreshSetupPhaseCm

#print axioms FreshSetupPhaseCm.row_exec
