/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SuccessfulDescendantMaskCm
public import ExpandedSparseCm
public import ExpandedSignedLedgerAppendCm
public import CompletedPrivateQuotaGateCm

public section

/-! Install the measured descendant count on the sparse solver's
count port and check the quota on that same wire. Only a passing
quota admits the reached expanded chronological row frames. -/
noncomputable section
namespace DescendantExpandedSparseCm

open BitTape BitXCode BitTape.Packing
open ExpandedLedgerSurveyCm (Record rows frame row cost)
open BitTape.PreHit.Main
open SparseSolverField (width)
open BitSparseCost (canonical)

set_option maxRecDepth 34000
set_option maxHeartbeats 5200000

abbrev Count := SuccessfulDescendantMaskCm.Port
abbrev Frames := ExpandedSignedLedgerAppendCm.Tape
abbrev Sparse := ExpandedSparseCm.Tape
abbrev Port := Count ⊕ (Frames ⊕ (Sparse ⊕ (Bool ⊕ Unit)))

local instance : DecidableEq Port := Classical.decEq _

@[expose] def sparsePacket (rs : List Record) (n : ℕ) (stream : Stream) (cursor : ℕ) :=
  let A := rows rs
  let r := Fintype.card (Fin A.length)
  let c := Fintype.card (Fin (LatePublicSparseErasure.keys id A).length)
  Packet.sample n.log2 r c (width r) stream cursor

@[expose] def sparseCoins (rs : List Record) (n : ℕ) (stream : Stream) (cursor : ℕ) :=
  LiteralSparsePacket.write (sparsePacket rs n stream cursor)

@[expose] def sparseAnswer (rs : List Record) {n : ℕ} (positive : 0 < n) (fit : n ≤ (rows rs).length)
    (stream : Stream) (cursor : ℕ) :=
  let pattern := LedgerWiedemannCm.rowPattern (rows rs) (ExpandedLedgerSurveyCm.sortedRows rs)
  let packet := sparsePacket rs n stream cursor
  let mark := PrivatePrefixSparseCm.mark pattern positive fit packet.1
  let seed := AutoField.seed mark
  let vectors := Law.seeds seed pattern ((), packet.2)
  (canonical seed pattern mark vectors).reply

@[expose] def answerAt : Sparse := .inl CorrectedPrefixSolveCm.answer
@[expose] def statusAt : Sparse := .inl CorrectedPrefixSolveCm.status


@[expose] def bank (count : Store Count Cell) (frames : Store Frames Cell) (solve : Store Sparse Cell)
    (quota ready tmp : List Cell) : Store Port Cell
  | .inl p => count p
  | .inr (.inl p) => frames p
  | .inr (.inr (.inl p)) => solve p
  | .inr (.inr (.inr (.inl false))) => quota
  | .inr (.inr (.inr (.inl true))) => ready
  | .inr (.inr (.inr (.inr ()))) => tmp

@[expose] def frameSource : Frames := .inr (.inr ())
@[expose] def countDest : Sparse := .inl (.inr false)
private def frameDest : Sparse := .inl (.inl (.inl (.inl (some .forward))))
private def scratch : Port := .inr (.inr (.inr (.inr ())))
private def readyWire : Port := .inr (.inr (.inr (.inl true)))

@[expose] def copyCount := Block.copy (.inl SuccessfulDescendantMaskCm.cleanCount : Port)
  (.inr (.inr (.inl countDest))) (by nofun)
private def copyRows := Block.copy (.inr (.inl frameSource) : Port) scratch (by nofun)

private def quotaLink : Link CompletedPrivateQuotaGateCm.Tape Port where
  toSlot
    | .inl .count => some (.inr (.inr (.inl countDest)))
    | .inr b => some (.inr (.inr (.inr (.inl b))))
    | _ => none
  fromSlot
    | .inr (.inr (.inl (.inl (.inr false)))) => some (.inl .count)
    | .inr (.inr (.inr (.inl b))) => some (.inr b)
    | _ => none
  forward := by rintro (i|i) p h; cases i <;> cases h; rfl; cases h; rfl
  backward := by
    rintro (_|(_|((((_|b)|_)| (g|u))))) i h
    · cases h
    · cases h
    · cases h
    · cases b <;> cases h; rfl
    · cases h
    · cases h
      rfl
    · cases h

private def frameMap : Bool → Port
  | false => scratch
  | true => .inr (.inr (.inl frameDest))

private theorem frameMap_inj : Function.Injective frameMap := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

private def frameLink : Link Bool Port where
  toSlot i := some (frameMap i)
  fromSlot j := if hit : ∃ i, frameMap i = j then some (Classical.choose hit) else none
  forward := by
    intro i j h
    cases h
    have hit : ∃ k, frameMap k = frameMap i := ⟨i,rfl⟩
    rw [dite_eq_left hit, Option.some.injEq]
    exact frameMap_inj (Classical.choose_spec hit)
  backward := by
    intro j i h
    by_cases hit : ∃ k, frameMap k = j
    · rw [dite_eq_left hit, Option.some.injEq] at h
      exact congrArg some (h ▸ Classical.choose_spec hit)
    · simp [hit] at h

private def solveLink : Link Sparse Port where
  toSlot i := some (.inr (.inr (.inl i)))
  fromSlot | .inr (.inr (.inl i)) => some i | _ => none
  forward := by intro i p h; cases h; rfl
  backward := by rintro (_|(_|(_|_))) i h <;> cases h; rfl

def gate := quotaLink.subcall CompletedPrivateQuotaGateCm.check
private def orient := frameLink.subcall PrivateRowChronologyCm.flush
def installFrames := copyRows.seq orient

private def reject := (Order.Control.one (fun (_ : View Port Cell) _ => .stay)).draw
private def accept := installFrames.draw.seq (solveLink.drawSub ExpandedSparseCm.block)
private def passes (v : View Port Cell) := v readyWire == some (.bit true)
def block := (copyCount.seq gate).draw.seq (Draw.Block.choose passes accept reject)

@[expose] def selected {A : Type} (rows : List A) (mask : List Bool) : List A :=
  ((rows.zip mask).filter Prod.snd).map Prod.fst

theorem selected_count {A : Type} (rows : List A) (mask : List Bool) (shape : rows.length = mask.length) :
    (selected rows mask).length = mask.count true := by
  induction rows generalizing mask with
  | nil => have empty : mask = [] := List.length_eq_zero_iff.mp shape.symm
           subst mask
           rfl
  | cons a rows ih =>
    cases mask with
    | nil => simp at shape
    | cons b bs =>
      have tail := ih bs (Nat.succ.inj shape)
      simp only [selected, List.length_map] at tail
      cases b <;> simp [selected, tail]

@[expose] def gateFee (n q : ℕ) :=
  3*n.size+4+1+CompletedPrivateQuotaGateCm.price n q

theorem measured (count : Store Count Cell) (frames : Store Frames Cell) (n q : ℕ)
    (measuredCount : count SuccessfulDescendantMaskCm.cleanCount = Compact.bin n) :
    (copyCount.seq gate).Exec
      (bank count frames (ExpandedSparseCm.start [] 0) (Compact.bin q) [] [])
      (bank count frames (ExpandedSparseCm.start [] n) [] (Compact.bin (decide (q≤n)).toNat) [])
      (gateFee n q) := by
  let safe := ExpandedSparseCm.start [] n
  let reg := CompletedPrivatePrefixCm.bank [] [] [] n
  have copied := Block.copy_exec (.inl SuccessfulDescendantMaskCm.cleanCount : Port) (.inr (.inr (.inl countDest)))
    (by nofun) (m:=bank count frames (ExpandedSparseCm.start [] 0) (Compact.bin q) [] [])
    (s:=bank count frames safe (Compact.bin q) [] []) measuredCount rfl rfl (by
      rintro (_|(_|(((p|b)|k)|(gateBit|u)))) h
      · rfl
      · rfl
      · rcases p with (_|_) <;> rfl
      · cases b <;> first | rfl | exact (h rfl).elim
      · rfl
      · cases gateBit <;> rfl
      · cases u; rfl)
  have checked := quotaLink.subrun (CompletedPrivateQuotaGateCm.check_exec reg n q rfl)
    (m:=bank count frames safe (Compact.bin q) [] [])
    (s:=bank count frames safe [] (Compact.bin (decide (q≤n)).toNat) [])
    (by rintro (p|p); cases p <;> rfl; cases p <;> rfl)
    (by rintro (p|p); cases p <;> rfl; cases p <;> rfl)
    (by rintro (_|(_|(_|(b|u)))) h; rfl; rfl; rfl; cases b <;> cases h; cases u; rfl)
  simpa only [gateFee, safe, copyCount, gate, Compact.bin_len] using copied.seq checked

@[expose] def frameFee (rs : List Record) :=
  3*(ExpandedSignedLedgerAppendCm.stream rs).length+4+1+((ExpandedSignedLedgerAppendCm.stream rs).length+1)

theorem installed (count : Store Count Cell) (frames : Store Frames Cell) (rs : List Record) (n : ℕ)
    (stored : frames frameSource = (ExpandedSignedLedgerAppendCm.stream rs).reverse) :
    installFrames.Exec (bank count frames (ExpandedSparseCm.start [] n) [] [.bit true] [])
      (bank count frames (ExpandedSparseCm.start rs n) [] [.bit true] []) (frameFee rs) := by
  let payload := ExpandedSignedLedgerAppendCm.stream rs
  let start := bank count frames (ExpandedSparseCm.start [] n) [] [.bit true] []
  let buffer := bank count frames (ExpandedSparseCm.start [] n) [] [.bit true] payload.reverse
  let done := bank count frames (ExpandedSparseCm.start rs n) [] [.bit true] []
  have copied := Block.copy_exec (.inr (.inl frameSource) : Port) scratch (by nofun)
    (m:=start) (s:=buffer) stored rfl rfl (by
      rintro (_|(_|(_|(b|u)))) h
      · rfl
      · rfl
      · rfl
      · cases b <;> rfl
      · cases u; exact (h rfl).elim)
  have oriented := frameLink.subrun (PrivateRowChronologyCm.flush_exec payload []) (m:=buffer) (s:=done)
    (by intro i; cases i <;> rfl) (by intro i; cases i; rfl; exact List.append_nil _)
    (by
      rintro (_|(_|((((((p|k)|g)|m)|b)|d)|(f|u)))) h
      · rfl
      · rfl
      · rfl
      · cases k <;> try rfl
        have found := frameLink.forward true (.inr (.inr (.inl frameDest))) rfl
        have absent : frameLink.fromSlot (.inr (.inr (.inl frameDest))) = none := h
        rw [absent] at found
        cases found
      · rfl
      · rfl
      · cases b <;> rfl
      · rfl
      · cases f <;> rfl
      · cases u
        have found := frameLink.forward false scratch rfl
        have absent : frameLink.fromSlot scratch = none := h
        rw [absent] at found
        cases found)
  simpa only [installFrames, copyRows, orient, frameFee, payload, List.length_reverse] using copied.seq oriented

theorem short (count : Store Count Cell) (frames : Store Frames Cell) (n q : ℕ)
    (measuredCount : count SuccessfulDescendantMaskCm.cleanCount = Compact.bin n) (short : n<q) :
    block.Exec (bank count frames (ExpandedSparseCm.start [] 0) (Compact.bin q) [] [])
      (bank count frames (ExpandedSparseCm.start [] n) [] [] [])
      [] (gateFee n q+1+3) := by
  have gateRun := measured count frames n q measuredCount
  rw [decide_eq_false (Nat.not_le_of_lt short)] at gateRun
  let before := bank count frames (ExpandedSparseCm.start [] n) [] [] []
  have stop : reject.Exec before before [] 1 :=
    (Order.Control.exec _ _ _ (fun _=>rfl)).draw
  exact gateRun.draw.seq (Draw.Block.choose_no (P:=accept) (cond:=passes) rfl stop)

theorem solve (count : Store Count Cell) (frames : Store Frames Cell) (rs : List Record)
    {n q : ℕ} (qPos : 0<q) (quota : q≤n) (fit : n≤(rows rs).length)
    (measuredCount : count SuccessfulDescendantMaskCm.cleanCount = Compact.bin n)
    (stored : frames frameSource = (ExpandedSignedLedgerAppendCm.stream rs).reverse)
    (limit : ℕ) (context : 0<limit) (countFit : rs.length.size≤limit)
    (localFits : ∀ req ∈ rs, TreeIO.width (frame req)≤limit ∧ Survey.wr (row req)≤limit ∧ cost req≤limit)
    (fair : Stream) (cursor : ℕ) :
    let positive := Nat.lt_of_lt_of_le qPos quota
    let coins := sparseCoins rs n fair cursor
    let answer := sparseAnswer rs positive fit fair cursor
    ∃ out, block.Exec (bank count frames (ExpandedSparseCm.start [] 0) (Compact.bin q) [] [])
        (bank count frames out [] [.bit true] []) coins
        (gateFee n q+1+(frameFee rs+1+ExpandedSparseCm.price rs n limit+2)) ∧
      Draw.Covers fair cursor coins ∧
      out answerAt = Validate.binary (MaterializedRecordEncoder.width (rows rs)) answer ∧
      out statusAt = [.bit answer.isSome] := by
  intro positive coins answer
  have gateRun := measured count frames n q measuredCount
  rw [decide_eq_true quota] at gateRun
  obtain ⟨out, ran, covered, valid, result⟩ :=
    ExpandedSparseCm.run rs n limit positive fit context countFit localFits fair cursor
  have loaded := installed count frames rs n stored
  have solved := solveLink.drawRun ran
    (m:=bank count frames (ExpandedSparseCm.start rs n) [] [.bit true] [])
    (s:=bank count frames out [] [.bit true] [])
    (fun _ => rfl) (fun _ => rfl) (by rintro (_|(_|(_|(b|u)))) h; rfl; rfl; cases h; cases b <;> rfl; cases u; rfl)
  have chosen := Draw.Block.choose_yes (D:=reject) (cond:=passes) rfl (loaded.draw.seq solved)
  exact ⟨out, by simpa only [block, accept, coins, sparseCoins, sparsePacket, List.nil_append] using gateRun.draw.seq chosen,covered,valid,result⟩

end DescendantExpandedSparseCm

#print axioms DescendantExpandedSparseCm.short
#print axioms DescendantExpandedSparseCm.solve
