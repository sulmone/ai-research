/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CompletedBandKeyReceiptCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedBandTargetQueueCm
import all CorrectedBandTargetQueueCm
import all CompletedBandKeyReceiptCm
import all CompactIndexedShellAllLabelsCm

public section

/-! Record exactly the accepted numerical targets as the all-label band
queue runs. The record key precedes the unmodified archive payload. -/
noncomputable section
namespace CompletedBandKeyQueueCm

open BitTape BitXCode
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedArchiveFrameCm (request)
open CorrectedPrivateSurveyCm (Public)
open CorrectedArchiveLedgerAppendCm (stream)
open CompactIndexedSourceScanCm (records)
open CorrectedBandTargetQueueCm (input load load_run returned resetFee store queue)
open CompletedBandKeyReceiptCm (ReachedKey certificate)
open PrivateCompletionDictionaryCm (ReachedTag)
open private scanLink reset reset_run live status from CorrectedBandTargetQueueCm

set_option maxHeartbeats 3100000
set_option maxRecDepth 32000

abbrev Tag := ReachedTag ReachedKey
abbrev Local := CorrectedBandTargetQueueCm.Port
abbrev Port := Local ⊕ Unit

@[expose] def bank (m : Store Local Cell) (log : List Cell) : Store Port Cell :=
  Sum.elim m (fun _ => log)

@[expose] def frames (tags : List Tag) := PrivateCompletionDictionaryCm.frames (PrivateCompletionDictionaryCm.records tags)

private theorem append_frames (as bs : List Tag) : frames (as ++ bs) = frames as ++ frames bs := by
  simp [frames, PrivateCompletionDictionaryCm.frames, PrivateCompletionDictionaryCm.records,
    BitTape.Packing.batch, List.flatMap_append]

private def localLink : Link Local Port where
  toSlot s := some (.inl s)
  fromSlot | .inl s => some s | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) j h <;> cases h; rfl

private def receiptLink : Link CompletedBandKeyReceiptCm.Port Port where
  toSlot | .inl s => some (.inl (.inl s)) | .inr u => some (.inr u)
  fromSlot | .inl (.inl s) => some (.inl s) | .inr u => some (.inr u) | _ => none
  forward := by rintro (_ | _) j h <;> cases h <;> rfl
  backward := by rintro ((_ | _) | _) i h <;> cases h <;> rfl

private def write := (receiptLink.subcall CompletedBandKeyReceiptCm.block).draw
private def idle := (Order.Control.one (fun (_ : View Port Cell) _ => .stay)).draw
private def successful (v : View Port Cell) : Bool := (v (.inl status)).isSome
private def stamp := Draw.Block.choose successful write idle

def lap := ((localLink.subcall load).draw.seq
  (localLink.drawSub (scanLink.drawSub CorrectedPublicAllLabelsCm.block))).seq
    (stamp.seq ((localLink.subcall reset).draw))

def block := lap.again (.inl live)

@[expose] def lapFee (w : Window) (is rest : List ℕ) (retained : Bool) (work stampCost : ℕ) :=
  CorrectedBandTargetQueueCm.loadFee w is + 1 + work + 1 +
    (stampCost + 2 + 1 + resetFee w rest retained)

private theorem one (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is rest : List ℕ) (old new log logged : List Cell) (retained : Bool)
    {coins : List Bool} {work stampCost : ℕ}
    (ran : CorrectedPublicAllLabelsCm.block.Exec
      (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old)
      (returned s w rest new retained) coins work)
    (marked : stamp.Exec (bank (store (returned s w rest new retained) (queue ws) (records is) [.mark]) log)
      (bank (store (returned s w rest new retained) (queue ws) (records is) [.mark]) logged)
      [] (stampCost + 2)) :
    lap.Exec (bank (input s is (w :: ws) old) log)
      (bank (input s is ws new) logged) coins (lapFee w is rest retained work stampCost) := by
  let start := store (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old)
    (queue ws) (records is) [.mark]
  let after := store (returned s w rest new retained) (queue ws) (records is) [.mark]
  have a := localLink.subrun (load_run s old w ws is)
    (m := bank (input s is (w :: ws) old) log) (s := bank start log)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have scanned := scanLink.drawRun ran (m := start) (s := after)
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | e) h
      · cases h
      · cases e <;> rfl)
  have b := localLink.drawRun scanned (m := bank start log) (s := bank after log)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have c := localLink.subrun (reset_run s w ws is rest new retained)
    (m := bank after logged) (s := bank (input s is ws new) logged)
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  simpa only [lap, lapFee, List.nil_append, List.append_nil] using (a.draw.seq b).seq (marked.seq c.draw)

theorem completed (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is : List ℕ) (old : List Public) {new : List Public} {rest : List ℕ} {retained : Bool}
    {coins : List Bool} {work : ℕ}
    (h : CorrectedBandAllLabelsCm.Completed s w is old new rest retained coins work) (log : List Cell) :
    ∃ tags : List Tag, ∃ charge,
      tags.length = (if retained then 1 else 0) ∧
      (tags.map ReachedTag.prime).Sublist [w.prime] ∧
      lap.Exec (bank (input s is (w :: ws) (stream old).reverse) log)
        (bank (input s is ws (stream new).reverse) ((frames tags).reverse ++ log))
        coins (lapFee w is rest retained work charge) := by
  cases h with
  | @hit r unread bound fit resident scanned rest coins work ran =>
    let tag : Tag := ⟨w.prime, r.archive.tree, ReachedKey.hit s w r unread ran⟩
    let frame := CorrectedPrivateSurveyCm.input (.inr (.archive (request r) bound fit))
    let next := (stream (old ++ [.archive (request r) bound fit])).reverse
    let after := store (returned s w rest next true) (queue ws) (records is) [.mark]
    let code := frames [tag]
    have same : code = Packing.segment (PrivateCompletionDictionaryCm.record (certificate w r)) := by
      change Packing.segment (PrivateCompletionDictionaryCm.record (w.prime, r.archive.tree)) ++ [] = _
      simp only [List.append_nil, certificate]
    have wrote := receiptLink.subrun (CompletedBandKeyReceiptCm.recorded s w r rest old bound fit log)
      (m := bank after log) (s := bank after (code.reverse ++ log))
      (by rintro (_ | u); rfl; cases u; rfl) (by
        rintro (_ | u)
        · rfl
        · cases u
          change (Packing.segment (PrivateCompletionDictionaryCm.record (certificate w r))).reverse ++ log =
            code.reverse ++ log
          rw [same]) (by
        rintro ((_ | e) | u) h
        · cases h
        · cases e <;> rfl
        · cases u; cases h)
    have marked := Draw.Block.choose_yes (D := idle) (show successful (peek (bank after log)) = true from rfl)
      wrote.draw
    have scan := (CorrectedPublicAllLabelsCm.hit s w r unread old bound fit resident ran).2
    exact ⟨[tag], CompletedBandKeyReceiptCm.price w frame (certificate w r), rfl, .refl _,
      one s w ws is rest _ _ log _ true scan marked⟩
  | @exhausted scanned rest coins work ran =>
    let after := bank (store (returned s w rest (stream old).reverse false) (queue ws) (records is) [.mark]) log
    have skip : idle.Exec after after [] 1 := by
      apply Block.Exec.draw
      apply Order.Control.exec
      intro i
      rfl
    have marked := Draw.Block.choose_no (P := write)
      (show successful (peek after) = false from rfl) skip
    have scan := (CorrectedPublicAllLabelsCm.exhausted s w (stream old).reverse ran).2
    exact ⟨[], 1, rfl, List.nil_sublist _, one s w ws is rest _ _ log log false scan marked⟩

/-- The additional tape contains just the certificates witnessed by
the existing all-label trace, in chronological order when reversed. -/
theorem reached (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    {w : Stream} {ws : List Window} {old new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : CorrectedBandAllLabelsCm.Trace s is w ws old new report coins work) (log : List Cell) :
    ∃ tags : List Tag, ∃ charged,
      tags.length = report.count true ∧
      (tags.map ReachedTag.prime).Sublist (ws.map Window.prime) ∧ Draw.Covers w 0 coins ∧
      block.Exec (bank (input s is ws (stream old).reverse) log)
        (bank (input s is [] (stream new).reverse) ((frames tags).reverse ++ log)) coins (charged + 1) := by
  suffices h : ∃ tags : List Tag, ∃ charged,
      tags.length = report.count true ∧ (tags.map ReachedTag.prime).Sublist (ws.map Window.prime) ∧
      Draw.Covers w 0 coins ∧ lap.Travel (.inl live) (bank (input s is ws (stream old).reverse) log)
        (bank (input s is [] (stream new).reverse) ((frames tags).reverse ++ log)) coins charged by
    obtain ⟨tags, charged, count, ordered, fair, ran⟩ := h
    exact ⟨tags, charged, count, ordered, fair, ran.exit rfl⟩
  induction trace generalizing log with
  | done w old => exact ⟨[], 0, rfl, .refl _, trivial, Draw.Runs.refl _ _⟩
  | @next w x xs old mid new rest retained coins tail report work later reached fair remaining ih =>
    obtain ⟨first, charge, firstLen, firstOrder, ran⟩ := completed s x xs is old reached log
    obtain ⟨tags, time, count, ordered, covered, through⟩ := ih ((frames first).reverse ++ log)
    have on : bank (input s is (x :: xs) (stream old).reverse) log (.inl live) ≠ [] := by
      change [Cell.mark] ≠ []
      simp
    have start := ran.travel on
    have chronological : Draw.Covers w 0 (coins ++ tail) := Draw.covers_append.mpr
      ⟨fair, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp covered⟩
    refine ⟨first ++ tags, lapFee x is rest retained work charge + 2 + time, ?_, ?_, chronological, ?_⟩
    · rw [List.length_append, firstLen, count]
      cases retained <;> simp [Nat.add_comm]
    · rw [List.map_append]
      exact firstOrder.append ordered
    · simpa only [append_frames, List.reverse_append, List.append_assoc] using start.trans through

end CompletedBandKeyQueueCm

#print axioms CompletedBandKeyQueueCm.completed
#print axioms CompletedBandKeyQueueCm.reached
