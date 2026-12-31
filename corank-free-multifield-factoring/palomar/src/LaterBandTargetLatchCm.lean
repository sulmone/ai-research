/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CorrectedBandAllLabelsCm
public import Batteries.Tactic.OpenPrivate
public import CorrectedBandTargetQueueCm
import all CorrectedBandTargetQueueCm

public section

/-! Read the actual success flag of each later-band target before the
ordinary reset clears it. Once a target exhausts the resident pool,
the failure tape stays marked. -/
noncomputable section
namespace LaterBandTargetLatchCm

open BitTape BitXCode
open TreeIO (tape)
open CompactSourceTemplateCm (Window)
open CorrectedPrivateSurveyCm (Public)
open CompactIndexedSourceScanCm (records)
open CorrectedArchiveLedgerAppendCm (stream)
open CorrectedBandTargetQueueCm (input load load_run returned lapFee store queue)
open private scanLink reset reset_run live status from CorrectedBandTargetQueueCm

set_option maxHeartbeats 3300000
set_option maxRecDepth 32000

abbrev Local := CorrectedBandTargetQueueCm.Port
abbrev Port := Local ⊕ Unit

@[expose] def flag : Port := .inr ()

@[expose] def bank (localState : Store Local Cell) (marked : List Cell) : Store Port Cell :=
  Sum.elim localState (fun _ => marked)

@[expose] def latch (failed : Bool) : List Cell := if failed then [.mark] else []

@[expose] def missed : List Bool → Bool
  | [] => false
  | x :: xs => !x || missed xs

theorem missed_append (xs ys : List Bool) : missed (xs ++ ys) = (missed xs || missed ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, missed, ih, Bool.or_assoc]

theorem clear_iff (report : List Bool) : latch (missed report) = [] ↔ ∀ b ∈ report, b = true := by
  induction report with
  | nil => simp [latch, missed]
  | cons b rest ih =>
    cases b with
    | false => simp [latch, missed]
    | true => simpa [latch, missed] using ih

private def localLink : Link Local Port where
  toSlot i := some (.inl i)
  fromSlot | .inl i => some i | _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (_ | _) i h <;> cases h; rfl

private def stampStep (v : View Port Cell) : Port → Cmd Cell
  | .inr () => if (v flag).isSome || (v (.inl status)).isSome then .stay else .push .mark
  | _ => .stay

private def stamp := Order.Control.one stampStep

def lap := (((localLink.subcall load).draw.seq
  (localLink.drawSub (scanLink.drawSub CorrectedPublicAllLabelsCm.block))).seq stamp.draw).seq
  (localLink.subcall reset).draw

def block := lap.again (.inl live)

private theorem stamped (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is rest : List ℕ) (new : List Cell) (failed retained : Bool) :
    let observed := store (returned s w rest new retained) (queue ws) (records is) [.mark]
    stamp.Exec (bank observed (latch failed)) (bank observed (latch (failed || !retained))) 1 := by
  intro observed
  apply Order.Control.exec
  rintro (_ | u)
  · rfl
  · cases u
    cases failed <;> cases retained <;> rfl

private theorem lap_run (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is rest : List ℕ) (old new : List Cell) (failed retained : Bool)
    {coins : List Bool} {work : ℕ}
    (ran : CorrectedPublicAllLabelsCm.block.Exec
      (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old)
      (returned s w rest new retained) coins work) :
    lap.Exec (bank (input s is (w :: ws) old) (latch failed))
      (bank (input s is ws new) (latch (failed || !retained))) coins (lapFee w is rest retained work + 2) := by
  let afterLoad := store (CorrectedIndexedPublicScanCm.bank (CompactIndexedSourceScanCm.input s w is) old)
    (queue ws) (records is) [.mark]
  let observed := store (returned s w rest new retained) (queue ws) (records is) [.mark]
  have a := localLink.subrun (load_run s old w ws is)
    (m := bank (input s is (w :: ws) old) (latch failed)) (s := bank afterLoad (latch failed))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have found := scanLink.drawRun ran (m := afterLoad) (s := observed) (fun _ => rfl) (fun _ => rfl)
    (by rintro (_ | e) h; cases h; cases e <;> rfl)
  have b := localLink.drawRun found (m := bank afterLoad (latch failed)) (s := bank observed (latch failed))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have c := stamped s w ws is rest new failed retained
  have d := localLink.subrun (reset_run s w ws is rest new retained)
    (m := bank observed (latch (failed || !retained))) (s := bank (input s is ws new) (latch (failed || !retained)))
    (fun _ => rfl) (fun _ => rfl) (by rintro (_ | u) h; cases h; cases u; rfl)
  have exactBudget : lapFee w is rest retained work + 2 =
      CorrectedBandTargetQueueCm.loadFee w is + 1 + work + 1 + 1 + 1 + CorrectedBandTargetQueueCm.resetFee w rest retained := by
    unfold lapFee
    omega
  rw [exactBudget]
  simpa only [lap, List.nil_append, List.append_nil] using (((a.draw.seq b).seq c.draw).seq d.draw)

theorem completed (s : Store FreshSetupEntryCm.Tape Cell) (w : Window) (ws : List Window)
    (is : List ℕ) (old : List Public) (failed : Bool) {new : List Public} {rest : List ℕ}
    {retained : Bool} {coins : List Bool} {work : ℕ}
    (h : CorrectedBandAllLabelsCm.Completed s w is old new rest retained coins work) :
    lap.Exec (bank (input s is (w :: ws) (stream old).reverse) (latch failed))
      (bank (input s is ws (stream new).reverse) (latch (failed || !retained)))
      coins (lapFee w is rest retained work + 2) := by
  apply lap_run s w ws is rest _ _ failed retained
  cases h with
  | hit r unread bound fit resident ran => exact (CorrectedPublicAllLabelsCm.hit s w r unread old bound fit resident ran).2
  | exhausted ran => exact (CorrectedPublicAllLabelsCm.exhausted s w (stream old).reverse ran).2

/-- The extra tape remains clear exactly when every target in this
reached band contributed a row and the input latch was clear. -/
theorem reached (s : Store FreshSetupEntryCm.Tape Cell) (is : List ℕ)
    {w : Stream} {ws : List Window} {old new : List Public} {report coins : List Bool} {work : ℕ}
    (trace : CorrectedBandAllLabelsCm.Trace s is w ws old new report coins work) (failed : Bool) :
    report.length = ws.length ∧ Draw.Covers w 0 coins ∧
      block.Exec (bank (input s is ws (stream old).reverse) (latch failed))
        (bank (input s is [] (stream new).reverse) (latch (failed || missed report)))
        coins (work + 2 * ws.length + 1) := by
  suffices h : report.length = ws.length ∧ Draw.Covers w 0 coins ∧
      lap.Travel (.inl live) (bank (input s is ws (stream old).reverse) (latch failed))
        (bank (input s is [] (stream new).reverse) (latch (failed || missed report)))
        coins (work + 2 * ws.length) by
    exact ⟨h.1, h.2.1, h.2.2.exit rfl⟩
  induction trace generalizing failed with
  | done w old =>
    cases failed <;> exact ⟨rfl, trivial, Draw.Runs.refl _ _⟩
  | @next w x xs old mid new rest retained coins tail report work later reached fair following ih =>
    have ran := completed s x xs is old failed reached
    have begins : bank (input s is (x :: xs) (stream old).reverse) (latch failed) (.inl live) ≠ [] := by
      change [Cell.mark] ≠ []
      simp
    have first := ran.travel begins
    have more := ih (failed || !retained)
    have chronological : Draw.Covers w 0 (coins ++ tail) := Draw.covers_append.mpr
      ⟨fair, by simpa only [Nat.zero_add, Nat.add_zero] using (Fair.covers_drop _ _ _ _).mp more.2.1⟩
    have timed := first.trans more.2.2
    refine ⟨congrArg Nat.succ more.1, chronological, ?_⟩
    simpa only [missed, Bool.or_assoc, List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using timed

end LaterBandTargetLatchCm

#print axioms LaterBandTargetLatchCm.reached
#print axioms LaterBandTargetLatchCm.clear_iff
