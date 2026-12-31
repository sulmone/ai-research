/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedBandTargetQueueCm
public import CorrectedPublicAllLabelsCm
public import Batteries.Tactic.OpenPrivate
import all CorrectedBandTargetQueueCm

public section

/-! Use the full released-label runner as the target's occurrence
scan while keeping the same ordered numeric queue and ledger. -/
noncomputable section
namespace CorrectedBandAllLabelsCm

open BitTape BitXCode
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open CompactIndexedSourceScanCm (records)
open CorrectedArchiveFrameCm (Request request)
open CorrectedBandTargetQueueCm (input load load_run returned lapFee store queue)
open private scanLink reset reset_run live from CorrectedBandTargetQueueCm

set_option maxHeartbeats 2900000
set_option maxRecDepth 29000

def lap := (load.draw.seq (scanLink.drawSub CorrectedPublicAllLabelsCm.block)).seq reset.draw

def block := lap.again live

theorem lap_run (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is rest : List ℕ) (old new : List Cell) (retained : Bool)
    {coins : List Bool} {work : ℕ}
    (reached : CorrectedPublicAllLabelsCm.block.Exec (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old)
      (returned s w rest new retained) coins work) :
    lap.Exec (input s is (w :: ws) old) (input s is ws new) coins (lapFee w is rest retained work) := by
  have ran := scanLink.drawRun reached
    (m := store (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old) (queue ws) (records is) [.mark])
    (s := store (returned s w rest new retained) (queue ws) (records is) [.mark])
    (fun _ => rfl) (fun _ => rfl) (by
      rintro (_ | e) h
      · cases h
      · cases e <;> rfl)
  simpa only [lap, lapFee, List.nil_append, List.append_nil] using
    ((load_run s old w ws is).draw.seq ran).seq (reset_run s w ws is rest new retained).draw

/-- A target either contributes the precise reached public row or is
explicitly skipped after the field scan reports no surviving archive. -/
inductive Completed (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (is : List ℕ)
    (old : List Public) : List Public → List ℕ → Bool → List Bool → ℕ → Prop
  | hit (r : Request) (unread : T) (bound : ℕ)
      (fit : ∀ pe ∈ Wave3GCRTParityRow.entries (request r),
        (Wave3GCRTParityLabels.code pe.1).size ≤ bound)
      (resident : s CompactSourcePlanCm.bookPort = tape (CorrectedArchiveBookMountCm.savedBook r))
      {scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
      (ran : CompactIndexedSourceScanCm.Reached CompactIndexedShellAllLabelsCm.attempt s w is scanned rest
        (tape (.pair r.archive.tree unread)) coins work) :
      Completed s w is old (old ++ [.archive (request r) bound fit]) rest true coins
        (work + 1 + 1 + (CorrectedShellLedgerCm.fee s r unread + 2))
  | exhausted {scanned rest : List ℕ} {coins : List Bool} {work : ℕ}
      (ran : CompactIndexedSourceScanCm.Reached CompactIndexedShellAllLabelsCm.attempt s w is scanned rest [] coins work) :
      Completed s w is old old rest false coins (work + 1 + 1 + (1 + 2))

theorem completed (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is : List ℕ) (old : List Public) {new : List Public} {rest : List ℕ} {retained : Bool}
    {coins : List Bool} {work : ℕ} (h : Completed s w is old new rest retained coins work) :
    lap.Exec (input s is (w :: ws) (CorrectedArchiveLedgerAppendCm.stream old).reverse)
      (input s is ws (CorrectedArchiveLedgerAppendCm.stream new).reverse) coins (lapFee w is rest retained work) := by
  apply lap_run s w ws is rest _ _ retained
  cases h with
  | hit r unread bound fit resident ran => exact (CorrectedPublicAllLabelsCm.hit s w r unread old bound fit resident ran).2
  | exhausted ran => exact (CorrectedPublicAllLabelsCm.exhausted s w (CorrectedArchiveLedgerAppendCm.stream old).reverse ran).2

/-- The second target uses the fair stream immediately after the first
target's actual draws, including draws made by an exhausted attempt. -/
inductive Trace (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ) :
    Stream → List Window → List Public → List Public → List Bool → List Bool → ℕ → Prop
  | done (stream : Stream) (old : List Public) : Trace s is stream [] old old [] [] 0
  | next {stream w ws old mid new rest retained coins tail report work later}
      (reached : Completed s w is old mid rest retained coins work)
      (fair : Draw.Covers stream 0 coins)
      (remaining : Trace s is (Fair.drop coins.length stream) ws mid new report tail later) :
      Trace s is stream (w :: ws) old new (retained :: report) (coins ++ tail)
        (lapFee w is rest retained work + 2 + later)

/-- Every queued target completes in order. The loop preserves every
committed frame and pays the sum of target charges plus the final exit. -/
theorem reached (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    {stream : Stream} {ws : List Window} {old new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : Trace s is stream ws old new report coins work) :
    report.length = ws.length ∧ Draw.Covers stream 0 coins ∧
      block.Exec (input s is ws (CorrectedArchiveLedgerAppendCm.stream old).reverse)
        (input s is [] (CorrectedArchiveLedgerAppendCm.stream new).reverse) coins (work + 1) := by
  suffices h : report.length = ws.length ∧ Draw.Covers stream 0 coins ∧
      lap.Travel live (input s is ws (CorrectedArchiveLedgerAppendCm.stream old).reverse)
        (input s is [] (CorrectedArchiveLedgerAppendCm.stream new).reverse) coins work by
    exact ⟨h.1, h.2.1, h.2.2.exit rfl⟩
  induction trace with
  | done stream old =>
    exact ⟨rfl, trivial, Draw.Runs.refl _ _⟩
  | @next stream w ws old mid new rest retained coins tail report work later target active remaining ih =>
    have a := (completed s w ws is old target).travel (i := live) (show [Cell.mark] ≠ [] by simp)
    have b := (Fair.covers_drop _ _ _ _).mp ih.2.1
    have both : Draw.Covers stream 0 (coins ++ tail) := Draw.covers_append.mpr
      ⟨active, by simpa only [Nat.zero_add, Nat.add_zero] using b⟩
    exact ⟨congrArg Nat.succ ih.1, both, a.trans ih.2.2⟩

end CorrectedBandAllLabelsCm

#print axioms CorrectedBandAllLabelsCm.completed
#print axioms CorrectedBandAllLabelsCm.reached
